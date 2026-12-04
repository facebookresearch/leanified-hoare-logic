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

"""Paths and limits of a grading installation, from the environment.

| Variable | Default |
|---|---|
| `LHL_ROOT` | the repository holding this runner (`runner/..`) |
| `LHL_TOOLCHAIN` | `~/.elan/toolchains/<lean-toolchain, elan-mangled>` |
| `LHL_ELAB`, `LHL_CHECK` | `$LHL_ROOT/.lake/build/bin/lhl-elab`, `.../lhl-check` |
| `LHL_COMPARATOR` | `~/comparator-435` (holds `bin/comparator`, `bin/lean4export`, `bin/fake-landrun.sh`) |
| `LHL_CACHE_DIR` | `$LHL_ROOT/runs/.cache` |
| `LHL_SCRATCH_DIR` | the system temporary directory |
| `LHL_MEMORY_MB` | 3072 (PROTOCOL §10.9) |
| `LHL_CHECK_TIMEOUT_S` | 120 (one `lhl-elab` or `lhl-check` run) |
| `LHL_COMPARATOR_TIMEOUT_S` | 600 |
| `LHL_MEMORY_CAP` | `auto` (= `systemd`: a cgroup per process), or `none` |
| `LHL_LEAN_SLOTS` | cores / 4 (grading processes at once, all runs of this user) |
"""

from __future__ import annotations

import hashlib
import os
import subprocess
from collections.abc import Mapping
from dataclasses import dataclass, field
from functools import cached_property
from pathlib import Path

from lhlrun import PROTOCOL_VERSION

RUNNER_DIR = Path(__file__).resolve().parent.parent


def elan_toolchain_dir(toolchain: str, home: Path) -> Path:
    """`leanprover/lean4:v4.35.0` -> `~/.elan/toolchains/leanprover--lean4---v4.35.0`."""
    mangled = toolchain.replace("/", "--").replace(":", "---")
    return home / ".elan" / "toolchains" / mangled


@dataclass(frozen=True)
class Config:
    root: Path
    toolchain_dir: Path
    elab_exe: Path
    check_exe: Path
    comparator_dir: Path | None
    cache_dir: Path
    scratch_dir: Path | None = None
    memory_mb: int = 3072
    check_timeout_s: float = 120.0
    comparator_timeout_s: float = 600.0
    memory_cap: str = "auto"
    protocol: str = PROTOCOL_VERSION
    #: Fixed library identity (tests); computed from git when `None`.
    library_sha_override: str | None = field(default=None)

    @classmethod
    def from_env(cls, env: Mapping[str, str] | None = None) -> Config:
        e = os.environ if env is None else env
        home = Path(e.get("HOME", str(Path.home())))
        root = Path(e.get("LHL_ROOT", str(RUNNER_DIR.parent))).resolve()
        toolchain = (root / "lean-toolchain").read_text().strip()
        tc_dir = Path(e["LHL_TOOLCHAIN"]) if "LHL_TOOLCHAIN" in e else elan_toolchain_dir(toolchain, home)
        bin_dir = root / ".lake" / "build" / "bin"
        cmp = Path(e.get("LHL_COMPARATOR", str(home / "comparator-435")))
        return cls(
            root=root,
            toolchain_dir=tc_dir,
            elab_exe=Path(e.get("LHL_ELAB", str(bin_dir / "lhl-elab"))),
            check_exe=Path(e.get("LHL_CHECK", str(bin_dir / "lhl-check"))),
            comparator_dir=cmp if (cmp / "bin" / "comparator").exists() else None,
            cache_dir=Path(e.get("LHL_CACHE_DIR", str(root / "runs" / ".cache"))),
            scratch_dir=Path(e["LHL_SCRATCH_DIR"]) if "LHL_SCRATCH_DIR" in e else None,
            memory_mb=int(e.get("LHL_MEMORY_MB", "3072")),
            check_timeout_s=float(e.get("LHL_CHECK_TIMEOUT_S", "120")),
            comparator_timeout_s=float(e.get("LHL_COMPARATOR_TIMEOUT_S", "600")),
            memory_cap=e.get("LHL_MEMORY_CAP", "auto"),
            # Set where the checkout has no git metadata (the container image).
            library_sha_override=e.get("LHL_LIBRARY_SHA") or None,
        )

    @property
    def toolchain(self) -> str:
        return (self.root / "lean-toolchain").read_text().strip()

    @property
    def lean_path(self) -> str:
        """`LEAN_PATH` for the checker executables: the library build, then Lean's own."""
        return ":".join(
            [str(self.root / ".lake" / "build" / "lib" / "lean"), str(self.toolchain_dir / "lib" / "lean")]
        )

    @cached_property
    def library_sha(self) -> str:
        """The library commit; `<sha>-dirty-<hash of the diff>` when the
        library sources differ from it, so cache keys never collide."""
        if self.library_sha_override is not None:
            return self.library_sha_override
        try:
            head = _git(self.root, "rev-parse", "HEAD").strip()
            diff = _git(self.root, "diff", "HEAD", "--", "LHL", "LHL.lean", "concurrency", "lakefile.toml",
                        "lean-toolchain")
        except (OSError, subprocess.CalledProcessError):
            return "unknown"
        if diff:
            return f"{head}-dirty-{hashlib.sha256(diff.encode()).hexdigest()[:16]}"
        return head


def _git(root: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(root), *args], check=True, capture_output=True, text=True
    ).stdout
