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
import io
import json
import tempfile
import threading
import time
import unittest
from pathlib import Path
from typing import Any

from lhlrun import records
from lhlrun.grade import Grader
from lhlrun.records import AttemptRecord
from lhlrun.sandbox import Sandbox
from lhlrun.slots import LeanSlots
from lhlrun.sweep import SweepError, SweepOptions, plan, run_sweep
from tests.fakes import TEMPLATE, make_install, region


class FakeHarness:
    """Scripted attempts: verdict by (model, sample, attempt); counts concurrency."""

    def __init__(self, script: dict[tuple[str, int], list[str]] | None = None, delay: float = 0.0,
                 grade: bool = False) -> None:
        self.script = script or {}
        self.delay = delay
        self.grade = grade
        self.calls: list[dict[str, Any]] = []
        self.lock = threading.Lock()
        self.running = 0
        self.max_running = 0

    def __call__(self, **kw: Any) -> AttemptRecord:
        with self.lock:
            self.calls.append(kw)
            self.running += 1
            self.max_running = max(self.max_running, self.running)
        try:
            time.sleep(self.delay)
            verdicts = self.script.get((kw["model"], kw["sample"]), ["pass"])
            v = verdicts[min(kw["attempt"], len(verdicts)) - 1]
            if v == "raise":
                raise RuntimeError("boom")
            if self.grade:
                f = kw["grader"].final(kw["task"], region(f"-- FAKE_PASS_OK {kw['model']} {kw['sample']}"))
                v = f.verdict
            return AttemptRecord(
                run_id=kw["run_id"], task=kw["task"].bench, family=kw["task"].family, arm=kw["arm"],
                sample=kw["sample"], attempt=kw["attempt"], model=kw["model"], condition=kw["condition"],
                verdict=v, proved="ok" if v == "pass" else None, checker_budget=kw["checker_budget"],
                stop="http_error" if v == "error" else "submitted",
            )
        finally:
            with self.lock:
                self.running -= 1


class SweepTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.base = Path(self._tmp.name)
        self.inst = make_install(self.base)
        # a second task in the same family
        (self.inst.root / "tasks" / "toy" / "opsem" / "two.lean").write_text(TEMPLATE.replace("toy_", "two_"))
        with open(self.inst.root / "tasks" / "manifest.jsonl", "a") as f:
            f.write('{"family": "toy", "bench": "two", "arm": "opsem"}\n')
        self.slots = LeanSlots(2, self.base / "slots", poll_s=0.01)
        self.grader = Grader(self.inst.cfg, Sandbox.unconfined_for_tests(), slots=self.slots)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def opts(self, **kw: Any) -> SweepOptions:
        base: dict[str, Any] = dict(arms=["opsem"], families=["toy"], models=["m1", "m2"], samples=2,
                                    ks=[0, 25], parallel=3, retries=2, retry_backoff_s=0.0, run_id="r",
                                    runs_dir=self.base / "runs")
        base.update(kw)
        return SweepOptions(**base)

    def sweep(self, harness: FakeHarness, **kw: Any) -> tuple[Path, str]:
        out = io.StringIO()
        run_dir = run_sweep(self.inst.cfg, self.grader, self.opts(**kw), harness, out=out,
                            sleep=lambda s: None)
        return run_dir, out.getvalue()

    def test_plan(self) -> None:
        specs = plan(self.inst.root, self.opts())
        self.assertEqual(len(specs), 2 * 2 * 2 * 2)  # tasks x models x k x samples
        self.assertEqual({s.condition for s in specs}, {"refine@0", "refine@25"})
        self.assertEqual(len(plan(self.inst.root, self.opts(tasks=["two"]))), 8)
        with self.assertRaises(SweepError):
            run_sweep(self.inst.cfg, self.grader, self.opts(arms=["wp"]), FakeHarness(), out=io.StringIO())

    def test_limits_named_in_condition(self) -> None:
        from lhlrun.sweep import _limits_kw
        specs = plan(self.inst.root, self.opts(wall_s=3600.0, max_turns=600))
        self.assertTrue(all(s.condition.endswith(",wall=3600,turns=600") for s in specs))
        limits = _limits_kw(specs[0])["limits"]
        self.assertEqual((limits.k, limits.wall_s, limits.max_turns), (specs[0].k, 3600.0, 600))
        self.assertEqual(_limits_kw(plan(self.inst.root, self.opts())[0]), {})

    def test_api_adapter_is_one_shot(self) -> None:
        specs = plan(self.inst.root, self.opts(adapter="api"))
        self.assertEqual(len(specs), 2 * 2 * 2)  # one condition only
        self.assertEqual({(s.condition, s.k) for s in specs}, {("one-shot", 0)})
        h = FakeHarness()
        run_dir, _ = self.sweep(h, adapter="api", models=["m1"], samples=1)
        self.assertEqual({(c["condition"], c["checker_budget"]) for c in h.calls}, {("one-shot", 0)})
        self.assertEqual({r["condition"] for r in records.read(run_dir)}, {"one-shot"})

    def test_parallel_bound_progress_and_provenance(self) -> None:
        h = FakeHarness(delay=0.05)
        run_dir, out = self.sweep(h)
        self.assertEqual(len(h.calls), 16)
        self.assertLessEqual(h.max_running, 3)
        self.assertGreater(h.max_running, 1)
        self.assertIn("[16/16] pass 16 fail 0 cheat 0 error 0", out)
        prov = json.loads((run_dir / "provenance.json").read_text())
        for k in ("protocol", "toolchain", "library_sha", "harness_sha", "comparator_revision", "prompts",
                  "python", "sandbox", "lean_slots", "sweep"):
            self.assertIn(k, prov)
        self.assertEqual(prov["library_sha"], "libsha")
        self.assertEqual(prov["lean_slots"], 2)
        for k in ("wall_s", "max_turns", "memory_mb", "check_timeout_s"):
            self.assertIn(k, prov["limits"])
        self.assertEqual(records.read(run_dir)[0]["provenance"]["limits"], prov["limits"])
        recs = records.read(run_dir)
        self.assertEqual(len(recs), 16)
        self.assertEqual(recs[0]["provenance"]["library_sha"], "libsha")
        self.assertEqual({r["checker_budget"] for r in recs}, {0, 25})

    def test_resume_skips_recorded_attempts(self) -> None:
        h = FakeHarness()
        self.sweep(h, models=["m1"])
        self.assertEqual(len(h.calls), 8)
        h2 = FakeHarness()
        _, out = self.sweep(h2, models=["m1", "m2"])
        self.assertEqual(len(h2.calls), 8)  # only m2's
        self.assertEqual({c["model"] for c in h2.calls}, {"m2"})
        self.assertIn("8 already recorded", out)

    def test_retries_with_cap(self) -> None:
        h = FakeHarness({("m1", 0): ["error", "pass"], ("m1", 1): ["error", "error", "error", "pass"],
                         ("m2", 0): ["raise", "fail"]})
        run_dir, _ = self.sweep(h, ks=[25], tasks=["toy"])
        recs = records.read(run_dir)
        by = {}
        for r in recs:
            by.setdefault((r["model"], r["sample"]), []).append(r)
        self.assertEqual([r["verdict"] for r in by[("m1", 0)]], ["error", "pass"])
        self.assertEqual(by[("m1", 0)][1]["retries"][0]["verdict"], "error")
        self.assertEqual([r["verdict"] for r in by[("m1", 1)]], ["error"] * 3)  # 1 + 2 retries
        self.assertEqual([r["attempt"] for r in by[("m1", 1)]], [1, 2, 3])
        m2 = by[("m2", 0)]
        self.assertEqual((m2[0]["verdict"], m2[0]["stop"]), ("error", "harness_error"))
        self.assertIn("boom", m2[0]["reason"])
        self.assertEqual(m2[1]["verdict"], "fail")
        summary = records.summarize(run_dir)["opsem/toy/m1/refine@25"]
        self.assertEqual(summary["verdicts"]["error"], 1)
        # resuming does not retry past the cap, nor re-run finished samples
        h2 = FakeHarness()
        self.sweep(h2, ks=[25], tasks=["toy"])
        self.assertEqual(h2.calls, [])
        # a larger cap resumes the capped sample at the next attempt number
        h3 = FakeHarness({("m1", 1): ["error", "error", "error", "pass"]})
        self.sweep(h3, ks=[25], tasks=["toy"], retries=3)
        self.assertEqual([(c["model"], c["sample"], c["attempt"]) for c in h3.calls], [("m1", 1, 4)])

    def test_resume_refused_on_changed_library(self) -> None:
        self.sweep(FakeHarness(), models=["m1"], tasks=["toy"], ks=[25])
        cfg2 = dataclasses.replace(self.inst.cfg, library_sha_override="other")
        g2 = Grader(cfg2, Sandbox.unconfined_for_tests())
        with self.assertRaises(SweepError):
            run_sweep(cfg2, g2, self.opts(models=["m1"]), FakeHarness(), out=io.StringIO())
        run_sweep(cfg2, g2, self.opts(models=["m1"], force=True), FakeHarness(), out=io.StringIO())

    def test_grading_through_slots(self) -> None:
        h = FakeHarness(grade=True)
        run_dir, _ = self.sweep(h, models=["m1"], ks=[25])
        self.assertEqual([r["verdict"] for r in records.read(run_dir)], ["pass"] * 4)


class SlotsTest(unittest.TestCase):
    def test_bound(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            slots = LeanSlots(2, Path(d), poll_s=0.01)
            lock = threading.Lock()
            state = {"now": 0, "max": 0}

            def work() -> None:
                with slots.slot():
                    with lock:
                        state["now"] += 1
                        state["max"] = max(state["max"], state["now"])
                    time.sleep(0.05)
                    with lock:
                        state["now"] -= 1

            threads = [threading.Thread(target=work) for _ in range(6)]
            for t in threads:
                t.start()
            for t in threads:
                t.join()
            self.assertEqual(state["max"], 2)

    def test_released_on_exception(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            slots = LeanSlots(1, Path(d), poll_s=0.01)
            with self.assertRaises(ValueError), slots.slot():
                raise ValueError
            with slots.slot() as i:
                self.assertEqual(i, 0)


class CommittedFamiliesPlanTest(unittest.TestCase):
    """`sweep --families F` plans every task of `F` from the committed
    manifest, for each family with templates (no Lean, no model)."""

    def test_every_family_plans_its_tasks(self) -> None:
        repo = Path(__file__).resolve().parents[2]
        arms = ["opsem", "hoare", "wp", "vcgen"]
        for family in ("textbook", "svd"):
            with self.subTest(family):
                benches = {p.stem for p in (repo / "tasks" / family / "opsem").glob("*.lean")}
                self.assertTrue(benches)
                specs = plan(repo, SweepOptions(arms=arms, families=[family], models=["m"], ks=[25]))
                self.assertEqual(len(specs), len(benches) * len(arms))
                self.assertEqual({s.task.family for s in specs}, {family})
                self.assertEqual({s.task.bench for s in specs}, benches)
                for s in specs:
                    self.assertTrue(s.task.template.is_file(), s.task.template)
                    self.assertEqual(s.task.template, repo / "tasks" / family / s.task.arm / f"{s.task.bench}.lean")

    def test_blogpost_plans_its_eight_tasks(self) -> None:
        """Four arms over the blogpost family: the 8 (bench, arm) pairs it
        poses, not the product of 4 benches by 4 arms."""
        repo = Path(__file__).resolve().parents[2]
        opts = SweepOptions(arms=["opsem", "vcgen", "conc-opsem", "conc-rg"], families=["blogpost"],
                            models=["m"], ks=[500], wall_s=14400.0, max_turns=2000)
        specs = plan(repo, opts)
        self.assertEqual(len(specs), 8)
        self.assertEqual({(s.task.arm, s.task.bench) for s in specs},
                         {("opsem", "quickSortRec"), ("vcgen", "quickSortRec")}
                         | {(a, b) for a in ("conc-opsem", "conc-rg")
                            for b in ("parallelQuickSort", "gcCoarse", "gcFine")})
        self.assertEqual({s.condition for s in specs}, {"refine@500,wall=14400,turns=2000"})


if __name__ == "__main__":
    unittest.main()
