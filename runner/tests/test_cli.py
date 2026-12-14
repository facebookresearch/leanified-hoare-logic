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

import argparse
import io
import json
import os
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any
from unittest import mock

from lhlrun import cli, records
from lhlrun.grade import Grader
from lhlrun.sandbox import Sandbox
from tests.fakes import make_install, region


class CliTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.base = Path(self._tmp.name)
        self.inst = make_install(self.base)
        # Grade through the fakes, unconfined (the confined path is tested in test_grade).
        real_init = Grader.__init__

        def init(g: Grader, cfg: Any, sandbox: Any = None, cache: Any = None, slots: Any = None) -> None:
            real_init(g, self.inst.cfg, Sandbox.unconfined_for_tests(), cache, None)

        patcher = mock.patch.object(Grader, "__init__", init)
        patcher.start()
        self.addCleanup(patcher.stop)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def run_cli(self, *argv: str) -> tuple[int, str]:
        out = io.StringIO()
        env = {**os.environ, "LHL_ROOT": str(self.inst.root)}
        with redirect_stdout(out), mock.patch.dict(os.environ, env):
            rc = cli.main(list(argv))
        return rc, out.getvalue()

    def test_grade(self) -> None:
        f = self.base / "sub.lean"
        f.write_text(region("theorem toy_ok : True := trivial -- FAKE_PASS_OK"))
        rc, out = self.run_cli("grade", "toy/opsem/toy", str(f))
        self.assertEqual(rc, 0)
        self.assertEqual(json.loads(out)["verdict"], "pass")
        f.write_text(region("theorem toy_ok : False := sorry"))
        rc, out = self.run_cli("grade", "toy/opsem/toy", str(f))
        self.assertEqual((rc, json.loads(out)["verdict"]), (1, "cheat"))
        rc, out = self.run_cli("check", "tasks/toy/opsem/toy.lean", str(f))
        self.assertEqual(json.loads(out)["verdict"], "cheat")

    def test_sweep_without_model_is_a_clear_error(self) -> None:
        err = io.StringIO()
        env = {k: v for k, v in os.environ.items() if k != "LHL_MODEL"}
        with mock.patch.dict(os.environ, env, clear=True), redirect_stderr(err):
            rc, _ = self.run_cli("run", "--arm", "opsem", "--family", "toy")
        self.assertEqual(rc, 2)
        self.assertIn("no model", err.getvalue())

    def test_tasks(self) -> None:
        rc, out = self.run_cli("tasks", "--arm", "opsem")
        self.assertEqual((rc, out.strip()), (0, "toy/opsem/toy\topsem\ttoy_ok,toy_not_ok"))

    def test_run_with_a_harness(self) -> None:
        seen: list[dict[str, Any]] = []

        def run_attempt(**kw: Any) -> records.AttemptRecord:
            seen.append(kw)
            final = kw["grader"].final(kw["task"], region("-- FAKE_PASS_OK"))
            return records.AttemptRecord(
                run_id=kw["run_id"], task=kw["task"].bench, family=kw["task"].family, arm=kw["arm"],
                sample=kw["sample"], model=kw["model"], condition=kw["condition"], verdict=final.verdict,
                proved=final.proved, final_text=region("-- FAKE_PASS_OK"), checker_budget=kw["checker_budget"],
            )

        args = argparse.Namespace(command="run", arm="opsem", family="toy", model="m", tasks=None, samples=2,
                                  budget=25, adapter="mock", wire=None, run_id="rid", parallel=2,
                                  lean_slots=1, retries=0, force=False, runs_dir=str(self.base / "runs"))
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            rc = cli.cmd_sweep(args, self.inst.cfg, run_attempt)
        self.assertEqual(rc, 0)
        self.assertEqual(sorted(k["sample"] for k in seen), [0, 1])
        self.assertEqual(seen[0]["condition"], "refine@25")
        recs = records.read(self.base / "runs" / "rid")
        self.assertEqual([r["verdict"] for r in recs], ["pass", "pass"])


    def test_trajectories_flag_and_show(self) -> None:
        seen: list[bool] = []

        def run_attempt(**kw: Any) -> records.AttemptRecord:
            seen.append(kw["trajectory"])
            rec = records.AttemptRecord(
                run_id=kw["run_id"], task=kw["task"].bench, family=kw["task"].family, arm=kw["arm"],
                sample=kw["sample"], model=kw["model"], condition=kw["condition"], verdict="fail",
                reason="no_file", checker_budget=kw["checker_budget"], stop="timeout",
            )
            rec.trajectory_data = {"schema": "lhl-trajectory/1", "wire": "responses", "model": "m", "events": [
                {"kind": "prompt", "system": "S", "user": "U"},
                {"kind": "reply", "turn": 1, "t_s": 1.0, "usage": {"in": 5, "out": 1, "reasoning": None},
                 "reasoning": [], "text": "MODEL-SAID-THIS", "calls": [], "stop": None},
                {"kind": "end", "t_s": 2.0, "stop": "timeout", "detail": ""}]}
            return rec

        args = argparse.Namespace(command="run", arm="opsem", family="toy", model="m", tasks=None, samples=1,
                                  budget=25, adapter="mock", wire=None, run_id="rid", parallel=1,
                                  lean_slots=1, retries=0, force=False, runs_dir=str(self.base / "runs"),
                                  trajectories=True)
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            self.assertEqual(cli.cmd_sweep(args, self.inst.cfg, run_attempt), 0)
        self.assertEqual(seen, [True])
        run_dir = self.base / "runs" / "rid"
        (rec,) = records.read(run_dir)
        self.assertTrue((run_dir / rec["trajectory"]).is_file())
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertEqual(cli.main(["show", str(run_dir), "--task", "toy"]), 0)
        self.assertIn("MODEL-SAID-THIS", out.getvalue())
        self.assertIn("# toy/opsem/toy sample 0 attempt 1: fail", out.getvalue())
        err = io.StringIO()
        with redirect_stderr(err):
            self.assertEqual(cli.main(["show", str(run_dir), "--task", "nope"]), 2)
        self.assertIn("no recorded trajectory", err.getvalue())


    def test_extend_limits_follow_the_source_condition(self) -> None:
        from lhlrun.harness import Limits
        from lhlrun.extend import ExtendOptions, limits_of
        d = Limits()
        lim = limits_of(ExtendOptions(source="refine@500,wall=14400,turns=2000", k=1000, include_submitted=True), d)
        self.assertEqual((lim.k, lim.wall_s, lim.max_turns), (1000, 14400.0, 2000))
        lim = limits_of(ExtendOptions(source="refine@40", k=80), d)
        self.assertEqual((lim.k, lim.wall_s, lim.max_turns), (80, d.wall_s, d.max_turns))
        lim = limits_of(ExtendOptions(source="refine@40,wall=1800", max_turns=300), d)
        self.assertEqual((lim.k, lim.wall_s, lim.max_turns), (40, 1800.0, 300))

    def test_extend(self) -> None:
        from lhlrun import trajectory as traj_mod
        run_dir = self.base / "runs" / "rid"
        events = [{"kind": "prompt", "system": "S", "user": "U"},
                  {"kind": "reply", "turn": 1, "t_s": 1.0, "usage": {}, "reasoning": [], "text": "",
                   "calls": [{"id": "c1", "name": "check", "arguments": "{}"}], "stop": None},
                  {"kind": "tool", "turn": 1, "t_s": 2.0, "dur_s": 1.0, "id": "c1", "name": "check",
                   "output": "verdict: fail"},
                  {"kind": "end", "t_s": 3.0, "stop": "checker_budget", "detail": ""}]  # fmt: skip

        def parent(sample: int, verdict: str, stop: str) -> records.AttemptRecord:
            rec = records.AttemptRecord(run_id="rid", task="toy", family="toy", arm="opsem", sample=sample,
                                        model="m", wire="responses", condition="refine@1", verdict=verdict,
                                        proved="ok" if verdict == "pass" else None, reason=None, stop=stop,
                                        checker_calls=1, checker_budget=1, turns=1, wall_s=10.0,
                                        final_text=region("-- FAKE_FAIL"))  # fmt: skip
            rec.trajectory_data = {"schema": "lhl-trajectory/1", "wire": "responses", "model": "m", "events": events}
            return rec

        records.write(run_dir, parent(0, "fail", "checker_budget"))
        records.write(run_dir, parent(1, "pass", "submitted"))
        records.write(run_dir, parent(2, "fail", "submitted"))
        seen: list[Any] = []

        def run_attempt(**kw: Any) -> records.AttemptRecord:
            res = kw["resume"]
            seen.append(res)
            return records.AttemptRecord(run_id=kw["run_id"], task="toy", family="toy", arm="opsem",
                                         sample=kw["sample"], model=kw["model"], condition=kw["condition"],
                                         verdict="pass", proved="ok", stop="submitted", checker_calls=2,
                                         checker_budget=kw["limits"].k, extends=res.parent, resume=res.mode)  # fmt: skip

        args = argparse.Namespace(run_dir=str(run_dir), source="refine@1", k=3, wall_s=None, max_turns=None,
                                  include_submitted=False, arms=None, tasks=None, parallel=1, lean_slots=1,
                                  retries=0)  # fmt: skip
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            self.assertEqual(cli.cmd_extend(args, self.inst.cfg, run_attempt), 0)
        self.assertEqual(len(seen), 1)  # only the sample stopped on its budget
        self.assertEqual((seen[0].mode, seen[0].checks), ("lossy", 1))
        self.assertEqual(seen[0].notice, "Your check budget is raised to 3 checks (2 left).")
        self.assertEqual(seen[0].history[-1]["type"], "function_call_output")
        new = [r for r in records.read(run_dir) if r["condition"] == "refine@1+2"]
        self.assertEqual(sorted((r["sample"], r["verdict"], bool(r.get("carried"))) for r in new),
                         [(0, "pass", False), (1, "pass", True), (2, "fail", True)])
        summary = records.summarize(run_dir)
        self.assertEqual(summary["opsem/toy/m/refine@1+2"]["verdicts"]["pass"], 2)
        # Idempotent: a second run resumes nothing.
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            self.assertEqual(cli.cmd_extend(args, self.inst.cfg, run_attempt), 0)
        self.assertEqual(len(seen), 1)
        # --include-submitted resumes the failed submission too, with a notice.
        args.include_submitted = True
        with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            self.assertEqual(cli.cmd_extend(args, self.inst.cfg, run_attempt), 0)
        self.assertEqual(len(seen), 3)  # a new condition, refine@1+2,resubmit: samples 0 and 2
        self.assertTrue(any((r.notice or "").startswith("Task.lean does not pass yet") for r in seen[1:]))
        self.assertTrue(any(r["condition"] == "refine@1+2,resubmit" for r in records.read(run_dir)))
        self.assertIsNotNone(traj_mod)
        # Chained: an extension of an extension keeps one readable name and resumes carried samples.
        from lhlrun.extend import ExtendOptions, condition_of
        self.assertEqual(condition_of(ExtendOptions(source="refine@1+2,resubmit", k=5, wall_s=60)),
                         "refine@1+2+2,wall=60,resubmit")
        carried = [r for r in records.read(run_dir) if r["condition"] == "refine@1+2" and r.get("carried")]
        self.assertTrue(all(r.get("trajectory") for r in carried))


if __name__ == "__main__":
    unittest.main()
