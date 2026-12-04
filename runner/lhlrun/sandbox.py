# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""bwrap sandboxes (PROTOCOL §6).  The runner refuses to run without bwrap.

Profiles:

* grading (`lhl-elab`, `lhl-check`, comparator): no network, the library
  build and the toolchain read-only, one private writable scratch directory;
* bash tool: no network, the packet writable, `/usr` and a minimal `/etc`
  readable, no Lean toolchain and no library.

Every profile uses `--unshare-all --die-with-parent --clearenv`, a fresh
`/tmp`, and a memory cap applied around bwrap: a cgroup, through a systemd
user scope (`MemoryMax`).  rlimits are not offered: Lean mmaps `.olean`
files and reserves a stack per worker thread, so `RLIMIT_AS` and
`RLIMIT_DATA` at 3 GB abort `lean` at start-up ("failed to create thread")
on a many-core machine while capping nothing useful (`docs/RUNNING.md`).
Without a systemd user instance, set `LHL_MEMORY_CAP=none` and cap the
whole runner from outside (a container's `--memory`).  The model HTTP client is not sandboxed:
it executes no model output.
"""

from __future__ import annotations

import os
import shutil
import signal
import subprocess
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path


class SandboxUnavailable(RuntimeError):
    """bwrap is missing or cannot create namespaces on this machine."""


#: `/etc` files a dynamically linked `/usr` binary may want; bound when present.
MINIMAL_ETC = ("/etc/ld.so.cache", "/etc/passwd", "/etc/group", "/etc/nsswitch.conf", "/etc/localtime")


@dataclass(frozen=True)
class Profile:
    """What one sandboxed process sees."""

    readonly: tuple[Path, ...]
    writable: tuple[Path, ...]
    chdir: Path
    env: Mapping[str, str] = field(default_factory=dict)
    etc: tuple[str, ...] = ("/etc/ld.so.cache",)
    #: Files replaced by `/dev/null` (not executable) and directories by an
    #: empty tmpfs, after `/usr` is mounted.
    hidden_files: tuple[Path, ...] = ()
    hidden_dirs: tuple[Path, ...] = ()


#: Executables that would run Lean; hidden from the `bash` tool wherever
#: they appear under `/usr` (checks stay exactly counted, decision 7).
LEAN_TOOL_NAMES = ("lean", "lake", "leanc", "leanmake", "elan", "elan-init", "lean4export", "comparator")
USR_BIN_DIRS = ("/usr/bin", "/usr/sbin", "/usr/local/bin", "/usr/local/sbin")
USR_LIB_DIRS = ("/usr/lib", "/usr/local/lib", "/usr/local", "/usr/share", "/usr/local/share")


def lean_under_usr(
    bin_dirs: Sequence[str] = USR_BIN_DIRS,
    lib_dirs: Sequence[str] = USR_LIB_DIRS,
    names: Sequence[str] = LEAN_TOOL_NAMES,
) -> tuple[tuple[Path, ...], tuple[Path, ...]]:
    """Lean executables (and their symlink targets under `/usr`) in the
    `bin_dirs`, and Lean installations (`lean*`, `.elan`, `elan`
    directories) in the `lib_dirs`."""
    files: list[Path] = []
    for d in bin_dirs:
        for name in names:
            p = Path(d) / name
            if p.is_symlink() or p.exists():
                files.append(p)
                real = p.resolve()
                if real != p and real.is_file() and str(real).startswith("/usr/"):
                    files.append(real)
    dirs: list[Path] = []
    for d in lib_dirs:
        base = Path(d)
        if not base.is_dir():
            continue
        for child in sorted(base.iterdir()):
            n = child.name.lower()
            if child.is_dir() and not child.is_symlink() and (
                n.startswith("lean") or n in (".elan", "elan")
            ):
                dirs.append(child)
    return tuple(dict.fromkeys(files)), tuple(dict.fromkeys(dirs))


def grading_profile(
    scratch: Path, readonly: Sequence[Path], env: Mapping[str, str]
) -> Profile:
    """The grading profile: `scratch` is the only writable path."""
    return Profile(readonly=tuple(readonly), writable=(scratch,), chdir=scratch, env=dict(env))


def bash_profile(packet: Path) -> Profile:
    """The `bash` tool: the packet only; no toolchain, no library, and any
    Lean installed under `/usr` hidden."""
    files, dirs = lean_under_usr()
    return Profile(
        readonly=(),
        writable=(packet,),
        chdir=packet,
        env={"PATH": "/usr/bin:/bin", "HOME": str(packet), "LANG": "C.UTF-8"},
        etc=MINIMAL_ETC,
        hidden_files=files,
        hidden_dirs=dirs,
    )


def bwrap_argv(profile: Profile, argv: Sequence[str], bwrap: str = "bwrap") -> list[str]:
    """The bwrap command line running `argv` under `profile`."""
    args = [
        bwrap,
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--clearenv",
        "--ro-bind", "/usr", "/usr",
    ]
    for link in ("bin", "lib", "lib64", "sbin"):
        target = Path("/") / link
        if target.is_symlink():
            args += ["--symlink", os.readlink(target), str(target)]
        elif target.exists():
            args += ["--ro-bind", str(target), str(target)]
    args += ["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
    for etc in profile.etc:
        if Path(etc).exists():
            args += ["--ro-bind", etc, etc]
    for path in profile.readonly:
        args += ["--ro-bind", str(path), str(path)]
    for path in profile.writable:
        args += ["--bind", str(path), str(path)]
    for path in profile.hidden_dirs:
        args += ["--tmpfs", str(path)]
    for path in profile.hidden_files:
        args += ["--ro-bind", "/dev/null", str(path)]
    args += ["--chdir", str(profile.chdir)]
    for key, value in sorted(profile.env.items()):
        args += ["--setenv", key, value]
    args += ["--", *argv]
    return args


def memory_cap_argv(memory_mb: int, mode: str) -> list[str]:
    """A prefix capping the memory of the process tree (a cgroup), or `[]`
    for `mode == "none"`.  `auto` and `systemd` need a systemd user
    instance and refuse to run without one."""
    if mode == "none" or memory_mb <= 0:
        return []
    if mode not in ("auto", "systemd"):
        raise SandboxUnavailable(f"LHL_MEMORY_CAP={mode!r}: expected auto, systemd or none")
    if shutil.which("systemd-run") and _user_systemd_ok():
        return ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={memory_mb}M", "--"]
    raise SandboxUnavailable(
        "no systemd user instance to cap memory; set LHL_MEMORY_CAP=none and cap the runner "
        "from outside (e.g. a container's --memory), see docs/RUNNING.md"
    )


_USER_SYSTEMD: bool | None = None


def _user_systemd_ok() -> bool:
    global _USER_SYSTEMD
    if _USER_SYSTEMD is None:
        try:
            r = subprocess.run(
                ["systemd-run", "--user", "--scope", "-q", "--", "true"],
                capture_output=True,
                timeout=20,
            )
            _USER_SYSTEMD = r.returncode == 0
        except (OSError, subprocess.TimeoutExpired):
            _USER_SYSTEMD = False
    return _USER_SYSTEMD


@dataclass(frozen=True)
class RunResult:
    returncode: int | None
    stdout: str
    stderr: str
    timed_out: bool
    wall_s: float

    @property
    def killed_by_signal(self) -> bool:
        return self.returncode is not None and self.returncode < 0


class Sandbox:
    """Runs commands under bwrap profiles."""

    def __init__(self, bwrap: str = "bwrap", memory_cap: str = "auto", *, _unconfined: bool = False) -> None:
        self.bwrap = bwrap
        self.memory_cap = memory_cap
        self._unconfined = _unconfined
        self._version: str | None = None

    @classmethod
    def unconfined_for_tests(cls) -> Sandbox:
        """No bwrap, no cap: only for the unit tests' fake executables."""
        return cls(memory_cap="none", _unconfined=True)

    def version(self) -> str:
        """The bwrap version after a working probe; raises `SandboxUnavailable`."""
        if self._unconfined:
            return "unconfined (tests)"
        if self._version is None:
            exe = shutil.which(self.bwrap)
            if exe is None:
                raise SandboxUnavailable(f"`{self.bwrap}` not found: the runner needs bubblewrap")
            probe = subprocess.run(
                bwrap_argv(Profile(readonly=(), writable=(), chdir=Path("/")), ["true"], exe),
                capture_output=True,
                text=True,
                timeout=30,
            )
            if probe.returncode != 0:
                raise SandboxUnavailable(f"bwrap cannot create a sandbox: {probe.stderr.strip()}")
            out = subprocess.run([exe, "--version"], capture_output=True, text=True, timeout=30)
            self._version = out.stdout.strip() or "bwrap"
        return self._version

    def command(self, profile: Profile, argv: Sequence[str], memory_mb: int) -> list[str]:
        if self._unconfined:
            return list(argv)
        self.version()
        return [*memory_cap_argv(memory_mb, self.memory_cap), *bwrap_argv(profile, argv, self.bwrap)]

    def run(self, profile: Profile, argv: Sequence[str], timeout_s: float, memory_mb: int) -> RunResult:
        """Run `argv` confined; kill the whole process group on timeout."""
        cmd = self.command(profile, argv, memory_mb)
        env = dict(profile.env) if self._unconfined else {"PATH": os.environ.get("PATH", "/usr/bin:/bin")}
        if not self._unconfined:
            # systemd-run needs to find the user bus; nothing reaches the sandbox (--clearenv).
            for key in ("XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS"):
                if key in os.environ:
                    env[key] = os.environ[key]
        t0 = time.monotonic()
        try:
            proc = subprocess.Popen(
                cmd,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                errors="replace",
                env=env,
                cwd=str(profile.chdir),
                start_new_session=True,
            )
        except OSError as e:
            return RunResult(127, "", f"cannot start {cmd[0]}: {e}", False, time.monotonic() - t0)
        try:
            out, err = proc.communicate(timeout=timeout_s)
            return RunResult(proc.returncode, out, err, False, time.monotonic() - t0)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            out, err = proc.communicate()
            return RunResult(None, out, err, True, time.monotonic() - t0)
