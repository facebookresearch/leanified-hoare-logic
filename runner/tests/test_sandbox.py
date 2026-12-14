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

import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from lhlrun import sandbox
from lhlrun.sandbox import Profile, Sandbox, SandboxUnavailable


def bwrap_works() -> bool:
    try:
        Sandbox(memory_cap="none").version()
        return True
    except SandboxUnavailable:
        return False


class ArgvTest(unittest.TestCase):
    def test_grading_profile_argv(self) -> None:
        p = sandbox.grading_profile(Path("/scr"), [Path("/lib/build"), Path("/tc")], {"LEAN_PATH": "/x"})
        argv = sandbox.bwrap_argv(p, ["lhl-elab", "a"])
        for flag in ("--unshare-all", "--die-with-parent", "--clearenv"):
            self.assertIn(flag, argv)
        self.assertNotIn("--share-net", argv)
        s = " ".join(argv)
        self.assertIn("--ro-bind /lib/build /lib/build", s)
        self.assertIn("--ro-bind /tc /tc", s)
        self.assertIn("--bind /scr /scr", s)
        self.assertIn("--setenv LEAN_PATH /x", s)
        self.assertEqual(argv[-3:], ["--", "lhl-elab", "a"])
        # the scratch dir is the only writable bind
        binds = [argv[i + 1] for i, a in enumerate(argv) if a == "--bind"]
        self.assertEqual(binds, ["/scr"])

    def test_bash_profile_has_no_toolchain(self) -> None:
        p = sandbox.bash_profile(Path("/pkt"))
        self.assertEqual(p.readonly, ())
        self.assertEqual(p.writable, (Path("/pkt"),))
        self.assertNotIn("LEAN_PATH", p.env)
        self.assertNotIn("elan", p.env["PATH"])

    def test_lean_under_usr_found_and_hidden(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            base = Path(d)
            (base / "bin").mkdir()
            (base / "lib" / "lean4" / "bin").mkdir(parents=True)
            (base / "lib" / "other").mkdir()
            for name in ("lean", "lake", "python3"):
                (base / "bin" / name).write_text("#!/bin/sh\n")
            (base / "bin" / "elan").symlink_to(base / "bin" / "lake")
            files, dirs = sandbox.lean_under_usr([str(base / "bin")], [str(base / "lib")])
            self.assertEqual({p.name for p in files}, {"lean", "lake", "elan"})
            self.assertEqual(dirs, (base / "lib" / "lean4",))
            prof = Profile(readonly=(), writable=(Path("/pkt"),), chdir=Path("/pkt"),
                           hidden_files=files, hidden_dirs=dirs)
            argv = sandbox.bwrap_argv(prof, ["true"])
            s = " ".join(argv)
            self.assertIn(f"--ro-bind /dev/null {base / 'bin' / 'lean'}", s)
            self.assertIn(f"--tmpfs {base / 'lib' / 'lean4'}", s)
            self.assertLess(argv.index("/usr"), argv.index("/dev/null"))

    def test_bash_profile_hides_usr_lean(self) -> None:
        with mock.patch.object(sandbox, "lean_under_usr",
                               return_value=((Path("/usr/bin/lean"),), (Path("/usr/lib/lean4"),))):
            p = sandbox.bash_profile(Path("/pkt"))
        self.assertEqual(p.hidden_files, (Path("/usr/bin/lean"),))
        self.assertEqual(p.hidden_dirs, (Path("/usr/lib/lean4"),))

    def test_memory_cap(self) -> None:
        self.assertEqual(sandbox.memory_cap_argv(3072, "none"), [])
        for mode in ("prlimit", "rlimit"):
            with self.assertRaises(SandboxUnavailable):
                sandbox.memory_cap_argv(3072, mode)
        with mock.patch.object(sandbox, "_user_systemd_ok", return_value=False), \
                self.assertRaises(SandboxUnavailable):
            sandbox.memory_cap_argv(3072, "auto")
        with mock.patch.object(sandbox, "_user_systemd_ok", return_value=True), \
                mock.patch.object(sandbox.shutil, "which", return_value="/usr/bin/systemd-run"):
            cap = sandbox.memory_cap_argv(3072, "auto")
        self.assertEqual(cap[:3], ["systemd-run", "--user", "--scope"])
        self.assertIn("MemoryMax=3072M", cap)

    def test_refuses_without_bwrap(self) -> None:
        with self.assertRaises(SandboxUnavailable):
            Sandbox(bwrap="no-such-bwrap-binary").version()


@unittest.skipUnless(bwrap_works(), "bwrap unavailable")
class LiveTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        base = Path(self._tmp.name).resolve()
        self.ro, self.rw = base / "ro", base / "rw"
        self.ro.mkdir()
        self.rw.mkdir()
        (self.ro / "f").write_text("hello")
        self.sb = Sandbox(memory_cap="none")
        self.profile = Profile(readonly=(self.ro,), writable=(self.rw,), chdir=self.rw, env={"PATH": "/usr/bin:/bin", "ONLY": "1"})

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def sh(self, script: str, timeout: float = 20.0) -> sandbox.RunResult:
        return self.sb.run(self.profile, ["/bin/sh", "-c", script], timeout, 0)

    def test_confinement(self) -> None:
        r = self.sh(f"cat {self.ro}/f; echo x > {self.rw}/out; echo y > {self.ro}/g; echo rc=$?")
        self.assertIn("hello", r.stdout)
        self.assertRegex(r.stdout, r"rc=[1-9]")  # read-only: the write fails (dash exits 2, bash 1)
        self.assertEqual((self.rw / "out").read_text(), "x\n")
        self.assertFalse((self.ro / "g").exists())

    def test_environment_cleared_and_home_hidden(self) -> None:
        r = self.sh("env; ls /home 2>&1; ls /root 2>&1")
        self.assertIn("ONLY=1", r.stdout)
        self.assertNotIn("HOME=", r.stdout)
        user = os.environ.get("USER", "")
        if user:
            self.assertNotIn(user, r.stdout)

    def test_no_network(self) -> None:
        r = self.sh("/usr/bin/python3 -c \"import socket; s=socket.socket(); s.settimeout(2); "
                    "s.connect(('1.1.1.1', 80))\" 2>&1; echo rc=$?")
        self.assertNotIn("rc=0", r.stdout)

    def test_hidden_file_is_not_executable(self) -> None:
        tool = self.ro / "lean"
        tool.write_text("#!/bin/sh\necho LEAN RAN\n")
        tool.chmod(0o755)
        libdir = self.ro / "lean4"
        libdir.mkdir()
        (libdir / "x").write_text("x")
        prof = Profile(readonly=(self.ro,), writable=(self.rw,), chdir=self.rw,
                       env={"PATH": "/usr/bin:/bin"}, hidden_files=(tool,), hidden_dirs=(libdir,))
        r = self.sb.run(prof, ["/bin/sh", "-c", f"{tool}; echo rc=$?; cat {tool} | wc -c; ls {libdir} | wc -l"], 20, 0)
        self.assertNotIn("LEAN RAN", r.stdout)
        self.assertIn("rc=126", r.stdout)
        self.assertEqual(r.stdout.split()[-2:], ["0", "0"])

    def test_timeout_kills(self) -> None:
        r = self.sh("sleep 30", timeout=1.0)
        self.assertTrue(r.timed_out)
        self.assertLess(r.wall_s, 10)


if __name__ == "__main__":
    unittest.main()
