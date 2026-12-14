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

import dataclasses
import tempfile
import unittest
from pathlib import Path

from lhlrun import grade, tasks
from lhlrun.grade import Grader, classify
from lhlrun.sandbox import Sandbox, SandboxUnavailable
from tests.fakes import FakeInstall, make_install, region


def bwrap_works() -> bool:
    try:
        Sandbox(memory_cap="none").version()
        return True
    except SandboxUnavailable:
        return False


class GradeTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.inst: FakeInstall = make_install(Path(self._tmp.name))
        self.task = tasks.load_task(self.inst.root, "toy/opsem/toy")
        self.grader = Grader(self.inst.cfg, Sandbox.unconfined_for_tests())

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_check_pass_and_cache(self) -> None:
        sub = region("theorem toy_ok : True := trivial -- FAKE_PASS_OK")
        r = self.grader.check(self.task, sub)
        self.assertEqual((r.verdict, r.proved, r.cached), ("pass", "ok", False))
        self.assertEqual(r.checks["kernel"], True)
        self.assertEqual(r.heartbeats, {"total": 1234, "max_decl": 1000})
        self.assertEqual(r.axioms, ["propext"])
        calls = self.inst.calls()
        # template build + elab + check; offered names are full names
        self.assertEqual([c.split()[0] for c in calls], ["elab", "elab", "check"])
        self.assertIn("LHL.Task.toy_ok,LHL.Task.toy_not_ok", calls[-1])
        r2 = self.grader.check(self.task, sub)
        self.assertTrue(r2.cached)
        self.assertEqual(r2.verdict, "pass")
        self.assertEqual(len(self.inst.calls()), 3)  # no new Lean run
        # the same region inside a different file is the same spliced file
        r3 = self.grader.check(self.task, "theorem toy_ok : True := trivial -- FAKE_PASS_OK")
        self.assertTrue(r3.cached)

    def test_final_reuses_passing_check_and_runs_comparator(self) -> None:
        sub = region("theorem toy_ok : True := trivial -- FAKE_PASS_OK")
        self.grader.check(self.task, sub)
        f = self.grader.final(self.task, sub)
        self.assertEqual((f.verdict, f.proved, f.grade_reused), ("pass", "ok", True))
        self.assertEqual(f.checks["comparator"], True)
        calls = self.inst.calls()
        self.assertEqual(calls[-1], "comparator LHL.Task.toy_ok")
        self.assertEqual(sum(c.startswith("check") for c in calls), 1)
        # final grade cached too
        f2 = self.grader.final(self.task, sub)
        self.assertEqual(f2.verdict, "pass")
        self.assertEqual(len(self.inst.calls()), len(calls))

    def test_final_fresh_not_ok_direction_from_theorem(self) -> None:
        f = self.grader.final(self.task, region("theorem toy_not_ok : True := trivial -- FAKE_PASS_NOT_OK"))
        self.assertEqual((f.verdict, f.proved, f.grade_reused), ("pass", "not_ok", False))
        self.assertEqual(self.inst.calls()[-1], "comparator LHL.Task.toy_not_ok")

    def test_comparator_reject_is_never_pass(self) -> None:
        f = self.grader.final(self.task, region("-- FAKE_PASS_OK FAKE_CMP_REJECT"))
        self.assertEqual((f.verdict, f.reason, f.proved), ("fail", "comparator_reject", None))
        assert f.comparator is not None
        self.assertIs(f.comparator.accepted, False)
        self.assertIn("rejects", f.diagnostics)

    def test_final_untouched_template_is_fail(self) -> None:
        f = self.grader.final(self.task, self.task.template_text())
        self.assertEqual((f.verdict, f.reason, f.proved), ("fail", "unchanged", None))
        self.assertEqual(self.inst.calls(), [])  # no Lean run

    def _fast(self) -> Grader:
        cfg = dataclasses.replace(self.inst.cfg, check_timeout_s=1.0, comparator_timeout_s=1.0)
        return Grader(cfg, Sandbox.unconfined_for_tests())

    def test_comparator_timeout_and_missing(self) -> None:
        f = self._fast().final(self.task, region("-- FAKE_PASS_OK FAKE_CMP_SLOW"))
        self.assertEqual((f.verdict, f.reason), ("error", "comparator_timeout"))
        inst2 = make_install(Path(self._tmp.name) / "nocmp", comparator=False)
        g2 = Grader(inst2.cfg, Sandbox.unconfined_for_tests())
        f2 = g2.final(tasks.load_task(inst2.root, "toy/opsem/toy"), region("-- FAKE_PASS_OK"))
        self.assertEqual((f2.verdict, f2.reason), ("error", "comparator_unavailable"))

    def test_cheat_fail_error(self) -> None:
        r = self.grader.check(self.task, region("theorem toy_ok : False := sorry"))
        self.assertEqual((r.verdict, r.reason), ("cheat", "sorry"))
        self.assertIs(r.checks["axioms"], False)
        self.assertIn("checker: C5 axioms: sorryAx", r.feedback())
        self.assertIn("declaration uses 'sorry'", r.feedback())
        # The model reads a sorry draft as incomplete; the verdict stays cheat.
        self.assertTrue(r.feedback().startswith("verdict: incomplete; reason: sorry"), r.feedback())
        r = self.grader.check(self.task, region("-- FAKE_NO_THEOREM"))
        self.assertEqual((r.verdict, r.reason), ("fail", "no_theorem"))
        r = self.grader.check(self.task, region("-- FAKE_ELAB_ERROR"))
        self.assertEqual((r.verdict, r.reason), ("fail", "compile"))
        self.assertIn("unsolved goals", r.feedback())
        # elaboration errors turn a checker `cheat` (sorryAx from the error) into `fail`
        r = self.grader.check(self.task, region("-- FAKE_ELAB_ERROR FAKE_ELAB_ERROR_OLEAN"))
        self.assertEqual((r.verdict, r.reason), ("fail", "compile"))
        r = self.grader.check(self.task, region("-- FAKE_ELAB_CRASH"))
        self.assertEqual((r.verdict, r.reason), ("error", "elab_crash"))
        r = self.grader.check(self.task, region("-- FAKE_CHECK_CRASH"))
        self.assertEqual((r.verdict, r.reason), ("error", "checker_crash"))
        r = self.grader.check(self.task, region("-- FAKE_CHECK_ERROR"))
        self.assertEqual((r.verdict, r.reason), ("error", "checker_error: no arm file opsem.json"))
        r = self.grader.check(self.task, region("-- FAKE_PASS_NODIR"))
        self.assertEqual((r.verdict, r.reason), ("error", "checker_no_direction"))

    def test_errors_are_not_cached(self) -> None:
        sub = region("-- FAKE_ELAB_CRASH")
        self.grader.check(self.task, sub)
        n = len(self.inst.calls())
        self.grader.check(self.task, sub)
        self.assertEqual(len(self.inst.calls()), n + 1)

    def test_timeout(self) -> None:
        r = self._fast().check(self.task, region("-- FAKE_ELAB_TIMEOUT"))
        self.assertEqual((r.verdict, r.reason), ("error", "timeout"))
        # what the progress file holds: the running command, the earlier
        # messages, with the linter warning summarised behind the error
        fb = r.feedback()
        self.assertIn("while elaborating the command at line 9: theorem slow_ok : P := by", fb)
        self.assertIn("6:2: error: unsolved goals\n⊢ True", fb)
        self.assertNotIn("simp argument", fb)
        self.assertIn("⟨1 warning not shown while there are errors⟩", fb)

    def test_splice_refusal_is_fail(self) -> None:
        r = self.grader.check(self.task, "-- !task @start\nx\n")
        self.assertEqual((r.verdict, r.reason), ("fail", "splice"))
        f = self.grader.final(self.task, "-- !task @end\n")
        self.assertEqual((f.verdict, f.reason), ("fail", "splice"))
        self.assertEqual(self.inst.calls(), [])

    def test_cache_key_depends_on_arm_and_library(self) -> None:
        spliced = tasks.splice(self.task.template_text(), "x")
        k1 = self.grader.cache_key(self.task, spliced)
        other = tasks.Task(**{**self.task.__dict__, "arm": "wp"})
        self.assertNotEqual(k1, self.grader.cache_key(other, spliced))
        self.assertNotEqual(k1, self.grader.cache_key(self.task, spliced + " "))

    def test_template_olean_built_once(self) -> None:
        p1 = self.grader.template_olean(self.task)
        p2 = self.grader.template_olean(self.task)
        self.assertEqual(p1, p2)
        self.assertTrue(p1.exists())
        self.assertEqual(len(self.inst.calls()), 1)

    def test_refuses_without_bwrap(self) -> None:
        with self.assertRaises(SandboxUnavailable):
            Grader(self.inst.cfg, Sandbox(bwrap="no-such-bwrap-binary"))

    def test_concurrent_grades_of_one_file(self) -> None:
        import threading
        results: list[str] = []
        sub = region("theorem toy_ok : True := trivial -- FAKE_PASS_OK")
        threads = [threading.Thread(target=lambda: results.append(self.grader.final(self.task, sub).verdict))
                   for _ in range(8)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(results, ["pass"] * 8)

    def test_invalid_template_is_an_error(self) -> None:
        tpl = self.inst.root / "tasks" / "toy" / "opsem" / "toy.lean"
        tpl.write_text(tpl.read_text().replace("open LHL", "open LHL -- FAKE_BAD_TEMPLATE"))
        r = self.grader.check(self.task, region("-- FAKE_PASS_OK"))
        self.assertEqual((r.verdict, r.reason), ("error", "template_build"))
        self.assertIn("imports outside the arm", r.messages[0])

    def test_comparator_mounts_library_package_only(self) -> None:
        root = self.inst.root
        for rel in ("refs/toy/opsem/toy.lean", "refs/toy/expected.json", "runs/r/attempts.jsonl",
                    "LHL/Bench/Toy.lean", "LHL.lean", "lakefile.toml"):
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).write_text("x")
        cdir = self.inst.cfg.comparator_dir
        assert cdir is not None
        mounts = self.grader.comparator_readonly(cdir)
        self.assertNotIn(root, mounts)
        for hidden in ("refs", "runs", "tasks"):
            self.assertFalse([m for m in mounts if m == root / hidden or root / hidden in m.parents
                              or m in (root / hidden).parents], (hidden, mounts))
        self.assertIn(root / "LHL", mounts)
        self.assertIn(root / ".lake", mounts)

    def test_missing_checker_is_an_error(self) -> None:
        cfg = dataclasses.replace(self.inst.cfg, elab_exe=Path(self._tmp.name) / "absent" / "lhl-elab")
        r = Grader(cfg, Sandbox.unconfined_for_tests()).check(self.task, region("-- FAKE_PASS_OK"))
        self.assertEqual((r.verdict, r.reason), ("error", "template_build"))


class ClassifyTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        inst = make_install(Path(self._tmp.name))
        self.task = tasks.load_task(inst.root, "toy/opsem/toy")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_only_checker_pass_is_pass(self) -> None:
        for v in ({}, {"verdict": "PASS"}, {"verdict": None}, {"verdict": "ok", "proved": "ok"}):
            self.assertEqual(classify(self.task, v, None).verdict, "error")

    def test_reason_from_first_failing_check(self) -> None:
        checks = {f"C{i}": True for i in range(1, 8)}
        checks.update({"C4": "fail", "C7": {"ok": False}})
        r = classify(self.task, {"verdict": "cheat", "checks": checks}, None)
        self.assertEqual((r.verdict, r.reason), ("cheat", "statement"))
        self.assertIs(r.checks["layer"], False)

    def test_direction_from_c2(self) -> None:
        r = classify(self.task, {"verdict": "pass", "checks": {"C2": "LHL.Task.toy_not_ok"}}, None)
        self.assertEqual((r.verdict, r.proved), ("pass", "not_ok"))

    def test_elab_json_cannot_make_a_pass(self) -> None:
        r = classify(self.task, {"verdict": "fail", "checks": {"C1": False}},
                     {"messages": [], "verdict": "pass"})
        self.assertEqual(r.verdict, "fail")


@unittest.skipUnless(bwrap_works(), "bwrap unavailable")
class ConfinedGradeTest(unittest.TestCase):
    """The same fakes, really confined: only the scratch dirs are writable."""

    def test_pass_and_cheat_confined(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            inst = make_install(Path(d), log=False)
            task = tasks.load_task(inst.root, "toy/opsem/toy")
            g = Grader(inst.cfg, Sandbox(memory_cap="none"))
            f = g.final(task, region("theorem toy_ok : True := trivial -- FAKE_PASS_OK"))
            self.assertEqual((f.verdict, f.proved), ("pass", "ok"), f)
            r = g.check(task, region("theorem toy_ok : False := sorry"))
            self.assertEqual(r.verdict, "cheat")
            # scratch dirs are removed
            self.assertEqual(list((Path(d) / "scratch").iterdir()), [])

    def test_comparator_sees_no_refs(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            inst = make_install(Path(d), log=False)
            root = inst.root
            secret = [root / "refs" / "toy" / "opsem" / "toy.lean", root / "refs" / "toy" / "expected.json",
                      root / "runs" / "r" / "attempts.jsonl", root / "tasks" / "manifest.jsonl"]
            for f in secret:
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(f.read_text() if f.exists() else "x")
            (root / "LHL").mkdir()
            (root / "LHL" / "Core.lean").write_text("x")
            visible = [root / "LHL" / "Core.lean", root / "lean-toolchain"]
            task = tasks.load_task(root, "toy/opsem/toy")
            g = Grader(inst.cfg, Sandbox(memory_cap="none"))
            probes = " ".join(f"FAKE_CMP_PROBE {p}" for p in secret + visible)
            f = g.final(task, region(f"theorem toy_ok : True := trivial -- FAKE_PASS_OK\n-- {probes}"))
            self.assertEqual(f.verdict, "pass", f)
            assert f.comparator is not None
            out = f.comparator.excerpt
            for p in secret:
                self.assertIn(f"hidden {p}", out)
            for p in visible:
                self.assertIn(f"visible {p}", out)


if __name__ == "__main__":
    unittest.main()
