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

"""End to end on the blogpost family's concurrent arms: a fake model drives
the agent harness on a committed template, graded by the real `lhl-elab`,
`lhl-check` and comparator in bwrap.

Skipped unless the checkers and `LHLConc` are built (`lake build LHL
LHLConc lhl-elab lhl-check`), bwrap works and comparator is installed
(`LHL_COMPARATOR`). Per arm (`conc-rg`, `conc-opsem`, on
`parallelQuickSort`): a trivial wrong proof is `fail`, a proof `pass`. The
conc-rg proof is the reference `refs/blogpost/conc-rg/parallelQuickSort.lean`;
the conc-opsem one has no reference (one per program) and is built here: the
rely-guarantee library (`LHLConc/Lemmas.lean`, `LHLConc/RG/*.lean`), the
evaluation lemmas (`LHL/Lib/Eval.lean`) and the quicksort's RG proof,
inlined after `end LHL.Task`, all proved from the definitions in scope.
About 2 minutes (four attempts, each graded with comparator).
"""

from __future__ import annotations

import json
import os
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from lhlrun import tasks
from lhlrun.config import Config
from lhlrun.grade import Grader
from lhlrun.harness import Limits, run_attempt
from lhlrun.models import GlobalBackoff, ModelClient, ModelConfig
from lhlrun.records import AttemptRecord
from lhlrun.sandbox import Sandbox, SandboxUnavailable
from tests.fakeapi import FakeAPI, r_call, r_text, responses_reply

REPO = Path(__file__).resolve().parents[2]
KEY_ENV = "LHL_TEST_API_KEY"


def _config() -> Config | None:
    try:
        cfg = Config.from_env()
        Sandbox(memory_cap=cfg.memory_cap).version()
    except (OSError, SandboxUnavailable):
        return None
    lib = cfg.root / ".lake" / "build" / "lib" / "lean"
    if not (cfg.elab_exe.exists() and cfg.check_exe.exists() and (lib / "LHLConc" / "Scope" / "RG.olean").exists()
            and (lib / "LHLConc" / "Programs" / "ParallelQuickSortRG.olean").exists()):
        return None
    if cfg.comparator_dir is None:
        return None
    return cfg


CFG = _config()

#: The modules a definitions-only proof of the quicksort inlines, in import order.
INLINED = ["LHL/Lib/Eval.lean", "concurrency/LHLConc/Lemmas.lean",
           *[f"concurrency/LHLConc/RG/{m}.lean" for m in ("Assn", "Triple", "Rules", "Par", "Call", "Arrays",
                                                           "Tactic")],
           *[f"concurrency/LHLConc/Programs/{m}.lean"
             for m in ("ParallelQuickSortRG/Model", "ParallelQuickSortRG/Partition", "ParallelQuickSortRG")]]


def opsem_region() -> str:
    """A conc-opsem proof of `parallelQuickSort`: the library and proof
    modules verbatim (imports dropped) after `end LHL.Task`, then the
    offered theorem back in `LHL.Task`."""
    parts = ["end LHL.Task\n"]
    for rel in INLINED:
        text = (REPO / rel).read_text(encoding="utf-8")
        parts.append("\n".join(ln for ln in text.splitlines() if not ln.startswith("import ")) + "\n")
    parts.append("namespace LHL.Task\nopen LHL\n\n"
                 "theorem parallelQuickSort_ok :\n"
                 "    LHL.Conc.CHolds LHL.Conc.Programs.ParallelQuickSort.spec "
                 "LHL.Conc.Programs.ParallelQuickSort.program :=\n"
                 "  LHL.Conc.Programs.ParallelQuickSort.RGProof.parallelQuickSort_holds\n")
    return "\n".join(parts)


WRONG = {
    "conc-rg": "theorem parallelQuickSort_ok :\n    LHL.Conc.RG.ProgramProvable LHL.Conc.Programs.ParallelQuickSort.spec "
               "LHL.Conc.Programs.ParallelQuickSort.program := by\n  trivial\n",
    "conc-opsem": "theorem parallelQuickSort_ok :\n    LHL.Conc.CHolds LHL.Conc.Programs.ParallelQuickSort.spec "
                  "LHL.Conc.Programs.ParallelQuickSort.program := by\n  intro σ₀ _ _ o _\n  trivial\n",
}


@unittest.skipIf(CFG is None, "needs lhl-elab, lhl-check, LHLConc built, bwrap and comparator")
class BlogpostEndToEndTest(unittest.TestCase):
    grader: Grader

    @classmethod
    def setUpClass(cls) -> None:
        assert CFG is not None
        cls.grader = Grader(CFG)

    def attempt(self, task: tasks.Task, region: str) -> tuple[AttemptRecord, str]:
        """One harness attempt: the model writes `region` into `Task.lean`,
        checks once, and stops; returns the record and the first request's
        user message."""
        text = tasks.splice(task.template_text(), region)
        script = [
            responses_reply([r_call("write", {"path": "Task.lean", "content": text})]),
            responses_reply([r_call("check", {}, "c2")]),
            responses_reply([r_text("Done.")]),
        ]
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(os.environ, {KEY_ENV: "sk-test"}), \
                FakeAPI(script) as api:
            cfg = ModelConfig(wire="responses", model="fake", base_url=api.url, key_env=KEY_ENV,
                              use_env_proxy=False, max_retries=0, backoff_base_s=0.01)
            t0 = time.monotonic()
            record = run_attempt(task=task, arm=task.arm, grader=self.grader, model_cfg=cfg,
                                 client=ModelClient(cfg, backoff=GlobalBackoff(), sleep=lambda _: None),
                                 limits=Limits(bash=False), root=REPO, run_id="e2e-blogpost",
                                 workdir=Path(tmp))
            print(f"\n  {task.id}: {record.verdict}/{record.reason} in {time.monotonic() - t0:.1f}s "
                  f"(lean {record.lean_s:.1f}s)", flush=True)
            user = json.dumps(api.requests[0].body)
        return record, user

    def test_conc_rg(self) -> None:
        task = tasks.load_task(REPO, "blogpost/conc-rg/parallelQuickSort")
        ref = (REPO / "refs" / "blogpost" / "conc-rg" / "parallelQuickSort.lean").read_text(encoding="utf-8")
        record, user = self.attempt(task, tasks.extract_region(ref))
        self.assertEqual((record.verdict, record.proved), ("pass", "ok"), record.diagnostics)
        # the workspace holds the concurrent sources and the arm's worked example
        for path in ("concurrency/LHLConc/RG/Program.lean", "concurrency/LHLConc/Bench/ParallelQuickSort.lean",
                     "concurrency/LHLConc/Examples/RGWorked.lean"):
            self.assertIn(path, user)
        record, _ = self.attempt(task, WRONG["conc-rg"])
        self.assertEqual(record.verdict, "fail", record.diagnostics)

    def test_conc_rg_semantics_is_forbidden(self) -> None:
        """The reference plus a fact proved on the interleaving semantics,
        used by the theorem: `cheat/layer` (`arms/conc-rg.json`)."""
        task = tasks.load_task(REPO, "blogpost/conc-rg/parallelQuickSort")
        ref = tasks.extract_region((REPO / "refs" / "blogpost" / "conc-rg" / "parallelQuickSort.lean")
                                   .read_text(encoding="utf-8"))
        head, _, proof = ref.rpartition("theorem parallelQuickSort_ok :")
        semantic = ("theorem parallelQuickSort_ok :" + proof).replace(
            ":= by\n", ":= by\n  have _h : ∀ σ : State, LHL.Conc.CSafe LHL.Conc.Programs.ParallelQuickSort.program.table\n"
            "      (.src (.basic .skip)) σ (fun _ => True) := fun σ o ho => by\n"
            "    cases ho with\n    | done _ => exact ⟨_, rfl, trivial⟩\n    | step h _ => cases h\n"
            "    | fault h => cases h\n", 1)
        result = self.grader.check(task, head + semantic)
        self.assertEqual((result.verdict, result.reason), ("cheat", "layer"), result.checker_messages)
        self.assertIn("LHL.Conc.CSafe", " ".join(result.checker_messages))

    def test_conc_opsem(self) -> None:
        task = tasks.load_task(REPO, "blogpost/conc-opsem/parallelQuickSort")
        record, user = self.attempt(task, opsem_region())
        self.assertEqual((record.verdict, record.proved), ("pass", "ok"), record.diagnostics)
        self.assertIn("concurrency/LHLConc/Semantics.lean", user)
        self.assertIn("concurrency/LHLConc/Examples/Worked.lean", user)
        self.assertNotIn("concurrency/LHLConc/RG/", user)
        record, _ = self.attempt(task, WRONG["conc-opsem"])
        self.assertEqual(record.verdict, "fail", record.diagnostics)


if __name__ == "__main__":
    unittest.main()
