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

"""lhlrun.oneshot: answer extraction and the ``api`` mode end to end."""

from __future__ import annotations

import os
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

from lhlrun import records
from lhlrun.grade_stub import StubGrader
from lhlrun.harness import run_attempt
from lhlrun.models import GlobalBackoff, ModelClient, ModelConfig
from lhlrun.oneshot import extract_answer
from tests.fakeapi import FakeAPI, error, m_text, messages_reply, r_text, responses_reply
from tests.harness_fixtures import PROOF, make_root, solved

KEY_ENV = "LHL_TEST_API_KEY"


class ExtractTest(unittest.TestCase):
    def test_last_lean_block_wins(self) -> None:
        answer = (
            "Plan:\n```lean\ntheorem draft : True := sorry\n```\n"
            "Shell:\n```bash\nls\n```\n"
            "Final:\n```lean\ntheorem a_ok : True := trivial\n```\nThanks."
        )
        self.assertEqual(extract_answer(answer), "theorem a_ok : True := trivial\n")

    def test_untagged_block_when_no_lean_block(self) -> None:
        self.assertEqual(extract_answer("```\nx\n```"), "x\n")
        self.assertEqual(extract_answer("```lean4 title\ny\n```"), "y\n")

    def test_markers_inside_the_block(self) -> None:
        answer = "```lean\nimport Foo\n-- !task @start\nbody\n-- !task @end\nend\n```"
        self.assertEqual(extract_answer(answer), "\nbody\n")
        self.assertEqual(extract_answer(f"```lean\n{solved()}```"), f"\n{PROOF}")

    def test_broken_markers_are_kept_for_the_grader(self) -> None:
        answer = "```lean\n-- !task @start\nbody\n```"
        self.assertEqual(extract_answer(answer), "-- !task @start\nbody\n")

    def test_no_block(self) -> None:
        self.assertIsNone(extract_answer("theorem a_ok : True := trivial"))
        self.assertIsNone(extract_answer(""))


class OneShotTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.base = Path(self._tmp.name)
        self.root, self.task = make_root(self.base)
        patcher = mock.patch.dict(os.environ, {KEY_ENV: "sk-oneshot"})
        patcher.start()
        self.addCleanup(patcher.stop)

    def run_api(
        self, script: list[Any], wire: str = "responses"
    ) -> tuple[records.AttemptRecord, FakeAPI, StubGrader]:
        grader = StubGrader()
        with FakeAPI(script) as api:
            cfg = ModelConfig(
                wire="messages" if wire == "messages" else "responses",
                model="test-model",
                base_url=api.url,
                key_env=KEY_ENV,
                use_env_proxy=False,
                max_retries=1,
                backoff_base_s=0.01,
                pause_on_overload=False,
            )
            record = run_attempt(
                task=self.task,
                arm="opsem",
                grader=grader,
                adapter="api",
                model_cfg=cfg,
                client=ModelClient(cfg, backoff=GlobalBackoff(), sleep=lambda _: None),
                root=self.root,
                checker_budget=25,
                condition="refine@25",
                run_id="rid",
                sample=3,
            )
        return record, api, grader

    def test_answer_is_graded(self) -> None:
        record, api, grader = self.run_api(
            [responses_reply([r_text(f"Here:\n```lean\n{PROOF}```\n")])]
        )
        self.assertEqual((record.verdict, record.proved, record.stop), ("pass", "ok", "submitted"))
        self.assertEqual((record.adapter, record.condition), ("api", "one-shot"))
        self.assertEqual((record.checker_calls, record.checker_budget, record.sample), (0, 0, 3))
        self.assertEqual(record.final_text, PROOF)
        self.assertEqual((record.turns, record.provenance.limits["k"]), (1, 0))
        self.assertEqual(grader.checks_seen, [])
        self.assertEqual(grader.finals_seen, [PROOF])
        self.assertTrue(record.provenance.prompt.startswith("opsem/oneshot:"))
        body = api.requests[0].body
        self.assertNotIn("tools", body)
        self.assertIn("```lean code block", body["instructions"])
        self.assertIn("inductive BigStep", body["input"][0]["content"][0]["text"])  # inlined
        self.assertEqual(
            record.tokens.to_json(), {"in": 100, "out": 10, "cached_in": 0, "reasoning": 5}
        )
        records.write(self.base / "runs", record)

    def test_messages_wire(self) -> None:
        record, api, _ = self.run_api(
            [messages_reply([m_text(f"```lean\n{solved()}```")])], "messages"
        )
        self.assertEqual((record.verdict, record.wire), ("pass", "messages"))
        self.assertNotIn("tools", api.requests[0].body)

    def test_no_code_block(self) -> None:
        record, _, grader = self.run_api([responses_reply([r_text("I think it holds.")])])
        self.assertEqual(
            (record.verdict, record.reason, record.final_text), ("fail", "no_answer", None)
        )
        self.assertEqual(grader.finals_seen, [])
        records.write(self.base / "runs", record)

    def test_rate_limit(self) -> None:
        record, _, grader = self.run_api([error(429), error(429)])
        self.assertEqual((record.verdict, record.stop), ("error", "rate_limit"))
        self.assertEqual(grader.finals_seen, [])

    def test_truncated_answer_is_graded_as_is(self) -> None:
        reply = responses_reply(
            [r_text("```lean\ntheorem toy_ok : X := by\n  sorry\n```")],
            status="incomplete",
            incomplete="max_output_tokens",
        )
        record, _, grader = self.run_api([reply])
        self.assertEqual(record.stop, "max_output_tokens")
        self.assertEqual(record.verdict, "cheat")
        self.assertEqual(len(grader.finals_seen), 1)


if __name__ == "__main__":
    unittest.main()
