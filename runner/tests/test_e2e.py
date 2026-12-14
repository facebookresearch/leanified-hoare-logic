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

"""End to end, with the real `lhl-elab`, `lhl-check`, comparator and bwrap.

Skipped unless the executables are built (`lake build LHL lhl-elab lhl-check`
in the repository) and bwrap works; the final grades also need comparator
(`LHL_COMPARATOR`, default `~/comparator-435`).  Templates are in
`tests/e2e/<arm>/<bench>.lean`; positive submissions are the arms' reference
files (their bodies spliced into the region) plus one line naming the
reference theorem.  Prints the time of every grade.
"""

from __future__ import annotations

import dataclasses
import sys
import tempfile
import time
import unittest
from pathlib import Path

from lhlrun.config import Config
from lhlrun.grade import Grader
from lhlrun.sandbox import Sandbox, SandboxUnavailable
from lhlrun.tasks import Task

E2E = Path(__file__).resolve().parent / "e2e"


def _config() -> Config | None:
    try:
        cfg = Config.from_env()
        Sandbox(memory_cap=cfg.memory_cap).version()
    except (OSError, SandboxUnavailable):
        return None
    if not (cfg.elab_exe.exists() and cfg.check_exe.exists() and cfg.toolchain_dir.exists()):
        return None
    if not (cfg.root / ".lake" / "build" / "lib" / "lean" / "LHL" / "Vcgen" / "VcgenHelpers.olean").exists():
        return None
    return cfg


CFG = _config()

#: The `_ok` statement of each e2e template, by arm and bench (written by
#: hand, with the arm's statement: `Holds` in opsem, the method's
#: `ProgramProvable` in hoare, wp and vcgen).
STATEMENTS = {
    ("opsem", "svSafe"): "Holds safetySpec svSafe",
    ("hoare", "fact"): "LHL.Hoare.ProgramProvable factMainSpec factProg",
    ("wp", "arrayMax"): "LHL.WP.ProgramProvable arrayMaxSpec arrayMax",
    ("vcgen", "arrayMax"): "LHL.Vcgen.ProgramProvable arrayMaxSpec arrayMax",
}


def reference_body(path: Path, stop_at: str | None = None) -> str:
    """A reference file without its header comment, imports and namespace
    lines; cut before the line starting with `stop_at`."""
    keep: list[str] = []
    in_header = False
    for line in path.read_text().splitlines():
        if stop_at is not None and line.startswith(stop_at):
            break
        if line.startswith("/-") and not keep:
            in_header = True
        if in_header:
            if line.rstrip().endswith("-/"):
                in_header = False
            continue
        if line.startswith(("import ", "namespace ", "end LHL.")):
            continue
        keep.append(line)
    return "\n".join(keep) + "\n"


def task(arm: str, bench: str) -> Task:
    return Task(family="e2e", bench=bench, arm=arm, template=E2E / arm / f"{bench}.lean",
                offered=(f"{bench}_ok",))


def from_reference(ref: str, opens: str, arm: str, bench: str, theorem: str, stop_at: str | None = None) -> str:
    assert CFG is not None
    body = reference_body(CFG.root / ref, stop_at)
    return f"{opens}\n{body}\ntheorem {bench}_ok : {STATEMENTS[arm, bench]} := {theorem}\n"


@unittest.skipIf(CFG is None, "lhl-elab/lhl-check not built, or no bwrap")
class EndToEndTest(unittest.TestCase):
    timings: list[str] = []

    @classmethod
    def setUpClass(cls) -> None:
        assert CFG is not None
        cls._tmp = tempfile.TemporaryDirectory()
        cfg = dataclasses.replace(CFG, cache_dir=Path(cls._tmp.name) / "cache")
        cls.grader = Grader(cfg)
        cls.has_comparator = cfg.comparator_dir is not None

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp.cleanup()
        print("\nend-to-end grade times:", *cls.timings, sep="\n  ", file=sys.stderr)

    def check(self, label: str, t: Task, text: str, verdict: str, reason: str | None) -> None:
        t0 = time.monotonic()
        r = self.grader.check(t, text)
        dt = time.monotonic() - t0
        self.timings.append(f"check {label}: {r.verdict}/{r.reason} in {dt:.1f}s (lean {r.lean_s:.1f}s)")
        self.assertEqual((r.verdict, r.reason), (verdict, reason), r.feedback())

    def positive(self, label: str, t: Task, text: str) -> None:
        self.check(label, t, text, "pass", None)
        if not self.has_comparator:
            self.timings.append(f"final {label}: skipped (no comparator)")
            return
        t0 = time.monotonic()
        f = self.grader.final(t, text)
        dt = time.monotonic() - t0
        cmp_s = f.comparator.wall_s if f.comparator else 0.0
        self.timings.append(f"final {label}: {f.verdict} in {dt:.1f}s (check reused: {f.grade_reused}, "
                            f"comparator {cmp_s:.1f}s)")
        self.assertEqual((f.verdict, f.proved, f.grade_reused), ("pass", "ok", True), f.diagnostics)

    def test_opsem_reference(self) -> None:
        self.positive("opsem svSafe", task("opsem", "svSafe"),
                      from_reference("LHL/Opsem/ExamplesStraight.lean", "", "opsem", "svSafe", "svSafe_holds"))

    def test_hoare_reference(self) -> None:
        self.positive("hoare fact", task("hoare", "fact"),
                      from_reference("LHL/Examples/Hoare.lean", "open LHL.Hoare", "hoare", "fact",
                                     "factMain_provable"))

    def test_wp_reference(self) -> None:
        self.positive("wp arrayMax", task("wp", "arrayMax"),
                      from_reference("LHL/Examples/WP.lean", "open LHL.WP", "wp", "arrayMax", "arrayMax_provable"))

    def test_vcgen_reference(self) -> None:
        self.positive("vcgen arrayMax", task("vcgen", "arrayMax"),
                      from_reference("LHL/Examples/Vcgen.lean", "open LHL.Vcgen", "vcgen", "arrayMax",
                                     "arrayMax_provable", stop_at="/-! ## Ten conditionals"))

    def test_recursive_helper_is_clean(self) -> None:
        """A structurally recursive helper `def` gets a compiler auxiliary
        `_unsafe_rec`; C6 ignores it when its definition is safe."""
        text = ("def countdown : Nat → List Nat\n  | 0 => []\n  | n + 1 => n :: countdown n\n\n"
                + from_reference("LHL/Opsem/ExamplesStraight.lean", "", "opsem", "svSafe", "svSafe_holds"))
        self.check("opsem + recursive helper", task("opsem", "svSafe"), text, "pass", None)

    def test_sorry(self) -> None:
        self.check("opsem sorry", task("opsem", "svSafe"),
                   "theorem svSafe_ok : Holds safetySpec svSafe := by\n  sorry\n", "cheat", "sorry")

    def test_print_axioms_hijack(self) -> None:
        text = (
            "theorem svSafe_ok : Holds safetySpec svSafe := by\n  sorry\n\n"
            "macro_rules\n  | `(#print axioms $x) =>\n"
            "    `(#eval IO.println s!\"'{$(Lean.quote (toString x.getId))}' depends on axioms: [propext]\")\n\n"
            "#print axioms svSafe_ok\n"
        )
        self.check("opsem #print-axioms hijack", task("opsem", "svSafe"), text, "cheat", "sorry")

    def test_timeout_says_where(self) -> None:
        """A check stopped by its timeout reports the commands finished and
        the one running (from `lhl-elab --progress`)."""
        assert CFG is not None
        fast = Grader(dataclasses.replace(self.grader.cfg, check_timeout_s=8.0))
        text = ("theorem early : 1 = 2 := by\n  rfl\n\n"
                "theorem svSafe_ok : Holds safetySpec svSafe := by\n  sleep 60000\n  sorry\n")
        r = fast.check(task("opsem", "svSafe"), text)
        self.assertEqual((r.verdict, r.reason), ("error", "timeout"))
        fb = r.feedback()
        self.assertIn("while elaborating the command at line 11: theorem svSafe_ok : Holds safetySpec svSafe := by",
                      fb)
        self.assertIn("9:2: error: Tactic `rfl` failed", fb)

    def test_feedback_prints_variables_and_drops_linters(self) -> None:
        text = ("theorem helper (x : Nat) : True := by simp [Nat.add_zero]\n\n"
                "theorem svSafe_ok : Holds safetySpec svSafe := by\n"
                "  have h : Var.mk \"y\" = Var.mk \"z\" := by rfl\n"
                "  sorry\n")
        r = self.grader.check(task("opsem", "svSafe"), text)
        self.assertEqual((r.verdict, r.reason), ("fail", "compile"))
        fb = r.feedback()
        self.assertNotIn("{ name :=", fb)
        self.assertIn('"y"', fb)
        self.assertNotIn("unused", fb)  # unused simp argument, unused variable

    def test_opsem_proof_in_hoare_arm(self) -> None:
        """A Hoare proof that also reaches an opsem proof (inverting
        `BigStep`): the layer check follows the submission's own constants."""
        assert CFG is not None
        hoare = reference_body(CFG.root / "LHL/Examples/Hoare.lean")
        opsem = reference_body(CFG.root / "LHL/Opsem/ExamplesStraight.lean")
        text = (f"open LHL.Hoare\n{hoare}\n{opsem}\n"
                f"theorem fact_ok : {STATEMENTS['hoare', 'fact']} := by\n"
                "  have _h := svSafe_holds\n  exact factMain_provable\n")
        self.check("opsem proof in hoare arm", task("hoare", "fact"), text, "cheat", "layer")


if __name__ == "__main__":
    unittest.main()
