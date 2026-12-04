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

"""lhlrun.harness: the agent loop against a fake model server and a stub grader."""

from __future__ import annotations

import json
import time
import os
import socket
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

from lhlrun import prompts, records, tasks, trajectory
from lhlrun.grade_stub import StubGrader
from lhlrun.harness import Limits, run_attempt
from lhlrun.models import GlobalBackoff, ModelClient, ModelConfig
from lhlrun.sandbox import Sandbox, SandboxUnavailable


def bwrap_works() -> bool:
    """bwrap installed and able to create a sandbox (user namespaces allowed), as in test_sandbox."""
    try:
        Sandbox(memory_cap="none").version()
        return True
    except SandboxUnavailable:
        return False
from tests.fakeapi import (
    FakeAPI,
    Recorded,
    Scripted,
    error,
    m_text,
    m_tool,
    messages_reply,
    r_call,
    r_text,
    responses_reply,
)
from tests.harness_fixtures import PROOF, make_root, solved

KEY_ENV = "LHL_TEST_API_KEY"
SECRET = "sk-test-secret-harness-42"

#: The record fields of PROTOCOL §5.
PROTOCOL_FIELDS = {
    "schema", "run_id", "task", "family", "arm", "sample", "attempt", "retries",
    "adapter", "model", "wire", "condition", "verdict", "proved", "reason", "checks",
    "axioms", "tokens", "wall_s", "model_s", "lean_s", "grade_s", "checker_calls",
    "checker_budget", "heartbeats", "grade_reused", "stop", "final_sha256",
    "cache_key", "provenance",
    "turns", "http_retries", "overload_wait_s",  # added by the runner (records.py), filled by the harness
}  # fmt: skip

NO_BASH = Limits(bash=False)


def outputs(request: Recorded) -> list[str]:
    """The tool results a ``/v1/responses`` request carries."""
    return [
        item["output"]
        for item in request.body["input"]
        if isinstance(item, dict) and item.get("type") == "function_call_output"
    ]


def tool_names(request: Recorded) -> list[str]:
    return [tool["name"] for tool in request.body.get("tools", [])]


class _Base(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.base = Path(self._tmp.name)
        self.root, self.task = make_root(self.base)
        patcher = mock.patch.dict(os.environ, {KEY_ENV: SECRET})
        patcher.start()
        self.addCleanup(patcher.stop)
        self.addCleanup(self._tmp.cleanup)

    def run_script(
        self,
        script: list[Any],
        *,
        wire: str = "responses",
        limits: Limits = NO_BASH,
        grader: StubGrader | None = None,
        model: dict[str, Any] | None = None,
        sleep: Any = None,
        **kw: Any,
    ) -> tuple[records.AttemptRecord, FakeAPI, StubGrader]:
        grader = grader or StubGrader()
        with FakeAPI(script) as api:
            cfg = ModelConfig(
                wire="messages" if wire == "messages" else "responses",
                model="test-model",
                base_url=api.url,
                key_env=KEY_ENV,
                use_env_proxy=False,
                **{"max_retries": 2, "backoff_base_s": 0.01, **(model or {})},
            )
            client = ModelClient(cfg, backoff=GlobalBackoff(), sleep=sleep or (lambda _: None))
            record = run_attempt(
                task=self.task,
                arm="opsem",
                grader=grader,
                model_cfg=cfg,
                client=client,
                limits=limits,
                root=self.root,
                run_id="rid",
                workdir=self.base,
                **kw,
            )
        return record, api, grader

    def assert_recordable(self, record: records.AttemptRecord) -> dict[str, Any]:
        written = records.write(self.base / "runs", record)
        line = json.loads(written.read_text().splitlines()[-1])
        self.assertEqual(set(line) - {"diagnostics"}, PROTOCOL_FIELDS)
        text = json.dumps(line)
        self.assertNotIn(SECRET, text)
        self.assertNotIn("final_text", line)
        return line


class HarnessTest(_Base):
    def test_edit_outside_markers_is_flagged_not_graded(self) -> None:
        edited = solved().replace("open LHL\n", "open LHL\nopen LHL.Interp\n")
        script = [
            responses_reply([r_call("write", {"path": "Task.lean", "content": edited})]),
            responses_reply([r_call("check", {}, "c2")]),
            responses_reply([r_text("Done.")]),
        ]
        record, api, grader = self.run_script(script)
        got = outputs(api.requests[2])
        self.assertTrue(got[-1].startswith("verdict: pass (proved ok)\nwarning: Task.lean differs from the task "
                                          "outside the markers (first at line 6)"), got[-1])
        # the verdict is the region's, as before; the note heads the diagnostics only
        self.assertEqual((record.verdict, record.proved), ("pass", "ok"))
        self.assertEqual(grader.checks_seen, [tasks.extract_region(edited)])
        self.assertTrue((record.diagnostics or "").startswith("warning: Task.lean differs"), record.diagnostics)

    def test_worked_example_in_the_workspace(self) -> None:
        paths = prompts.arm_examples("opsem")
        self.assertEqual(paths, ["LHL/Opsem/Worked.lean"])
        script = [
            responses_reply([r_call("read", {"path": paths[0], "limit": 20})]),
            responses_reply([r_text("Done.")]),
        ]
        _, api, _ = self.run_script(script)
        self.assertIn("A worked example of the opsem method", outputs(api.requests[1])[0])
        user = json.dumps(api.requests[0].body)
        self.assertIn("Worked example of the method, in the working directory", user)
        self.assertIn(paths[0], user)

    def test_write_check_submit(self) -> None:
        script = [
            responses_reply([r_call("write", {"path": "Task.lean", "content": solved()})]),
            responses_reply([r_call("check", {}, "c2")]),
            responses_reply([r_text("Done.")]),
        ]
        record, api, grader = self.run_script(script)
        self.assertEqual((record.verdict, record.proved, record.stop), ("pass", "ok", "submitted"))
        self.assertEqual(record.checker_calls, 1)
        self.assertEqual(record.checker_budget, 25)
        self.assertEqual((record.turns, record.http_retries), (3, 0))
        self.assertEqual(record.provenance.limits["k"], 25)
        self.assertEqual(record.provenance.limits["wall_s"], 900.0)
        self.assertEqual(record.condition, "refine@25")
        self.assertTrue(record.grade_reused)
        self.assertEqual(record.final_text, tasks.extract_region(solved()))
        self.assertIn(PROOF, record.final_text or "")
        self.assertEqual(grader.checks_seen, [record.final_text])
        self.assertEqual(
            record.tokens.to_json(), {"in": 300, "out": 30, "cached_in": 0, "reasoning": 15}
        )
        self.assertEqual(record.lean_s, 0.5)  # the check's; the final grade was reused
        self.assertEqual(
            (record.adapter, record.model, record.wire), ("lhl-harness", "test-model", "responses")
        )
        self.assertEqual(record.provenance.api_host, "127.0.0.1")
        self.assertTrue(record.provenance.prompt.startswith("opsem/harness@k25:"))
        self.assertEqual(record.provenance.toolchain, "leanprover/lean4:v4.35.0")
        # The tools offered, and what check returned to the model.
        self.assertEqual(tool_names(api.requests[0]), ["read", "write", "edit", "check"])
        check_result = outputs(api.requests[2])[-1]
        self.assertTrue(check_result.startswith("verdict: pass (proved ok)"))
        # The prompt carries the template and the imported sources, not the references.
        user = api.requests[0].body["input"][0]["content"][0]["text"]
        self.assertIn("- `LHL/Core.lean`: the trusted core", user)
        self.assertIn("- `LHL/Interp/Sound.lean`", user)
        self.assertNotIn("inductive BigStep", user)  # listed, not inlined: read from the workspace
        self.assertNotIn("reference_proof", user)
        line = self.assert_recordable(record)
        self.assertEqual(line["final_sha256"], records.sha256_text(record.final_text or ""))
        self.assertTrue((self.base / "runs" / "final" / f"{line['final_sha256']}.lean").exists())

    def test_workspace_is_removed(self) -> None:
        self.run_script([responses_reply([r_text("nothing")])])
        self.assertEqual(list(self.base.glob("lhl-attempt-*")), [])

    def test_k0_offers_no_check(self) -> None:
        script = [
            responses_reply([r_call("check", {})]),
            responses_reply([r_text("ok")]),
        ]
        record, api, grader = self.run_script(script, checker_budget=0)
        self.assertEqual(tool_names(api.requests[0]), ["read", "write", "edit"])
        self.assertIn("unknown tool 'check'", outputs(api.requests[1])[0])
        self.assertNotIn("`check`", api.requests[0].body["instructions"])
        self.assertEqual((record.checker_calls, record.checker_budget), (0, 0))
        self.assertEqual(record.condition, "refine@0")
        self.assertEqual(grader.checks_seen, [])
        # The untouched template still has its sorries: graded, not skipped.
        self.assertEqual((record.verdict, record.reason), ("cheat", "sorry"))

    def test_checker_budget_stop(self) -> None:
        script = [
            responses_reply([r_call("check", {}, "a")]),
            responses_reply([r_call("check", {}, "b"), r_call("read", {"path": "Task.lean"}, "c")]),
            responses_reply([r_text("never reached")]),
        ]
        record, api, grader = self.run_script(script, checker_budget=1)
        self.assertEqual(record.stop, "checker_budget")
        self.assertEqual(record.checker_calls, 1)
        self.assertEqual(len(api.requests), 2)
        self.assertEqual(len(grader.checks_seen), 1)
        self.assertEqual(len(grader.finals_seen), 1)  # graded as left
        self.assertEqual(record.verdict, "cheat")

    def test_max_turns(self) -> None:
        script = [
            responses_reply([r_call("read", {"path": "Task.lean"}, f"r{i}")]) for i in range(3)
        ]
        record, api, _ = self.run_script(script, limits=Limits(bash=False, max_turns=2))
        self.assertEqual(record.stop, "max_turns")
        self.assertEqual(len(api.requests), 2)
        self.assertIn("-- !task @start", outputs(api.requests[1])[0])

    def test_wall_timeout(self) -> None:
        slow = Scripted(responses_reply([r_text("late")]).body, delay_s=1.5)
        record, _, grader = self.run_script([slow], limits=Limits(bash=False, wall_s=1.0))
        self.assertEqual(record.stop, "timeout")
        self.assertEqual(len(grader.finals_seen), 1)
        self.assertLess(record.wall_s, 1.5)

    def test_overload_waits_do_not_use_the_wall_limit(self) -> None:
        # Two 503s whose real back-off waits (0.5 s + 1.0 s at most) outlast
        # the 1 s wall limit: the clock stops while the server is overloaded.
        script = [error(503), error(503), responses_reply([r_text("done")])]
        record, api, _ = self.run_script(
            script, limits=Limits(bash=False, wall_s=1.0),
            model={"backoff_base_s": 0.6}, sleep=time.sleep)
        self.assertEqual(record.stop, "submitted")
        self.assertEqual(len(api.requests), 3)
        self.assertGreater(record.overload_wait_s, 0.5)
        self.assertGreater(record.wall_s, record.overload_wait_s)

    def test_rate_limit_is_an_error_not_graded(self) -> None:
        # With the pause off, 429s use max_retries as other errors do.
        record, api, grader = self.run_script([error(429)] * 3, model={"pause_on_overload": False})
        self.assertEqual(
            (record.verdict, record.stop, record.reason), ("error", "rate_limit", "rate_limit")
        )
        self.assertEqual(len(api.requests), 3)
        self.assertEqual((record.http_retries, record.turns), (2, 0))
        self.assertEqual(grader.finals_seen, [])
        self.assertIn("HTTP 429", record.diagnostics)
        self.assert_recordable(record)

    def test_http_error(self) -> None:
        record, _, grader = self.run_script([error(401, "invalid key")])
        self.assertEqual((record.verdict, record.stop), ("error", "http_error"))
        self.assertEqual(grader.finals_seen, [])

    def test_context_length_is_graded(self) -> None:
        record, _, grader = self.run_script([error(400, "too long", "context_length_exceeded")])
        self.assertEqual(record.stop, "context_length")
        self.assertEqual(len(grader.finals_seen), 1)

    def test_max_output_tokens_and_refusal(self) -> None:
        truncated = responses_reply([], status="incomplete", incomplete="max_output_tokens")
        record, _, _ = self.run_script([truncated])
        self.assertEqual(record.stop, "max_output_tokens")
        refused = messages_reply([], stop_reason="refusal")
        record, _, _ = self.run_script([refused], wire="messages")
        self.assertEqual(record.stop, "refusal")

    def test_broken_markers(self) -> None:
        def script(content: str) -> list[Any]:
            return [
                responses_reply([r_call("write", {"path": "Task.lean", "content": content})]),
                responses_reply([r_call("check", {})]),
                responses_reply([r_text("done")]),
            ]

        broken = "-- !task @start\ntheorem toy_ok : True := trivial\n"
        record, api, grader = self.run_script(script(broken))
        self.assertIn("not counted", outputs(api.requests[2])[-1])
        self.assertEqual(record.checker_calls, 0)
        self.assertEqual(grader.checks_seen, [])
        self.assertEqual((record.verdict, record.reason), ("fail", "splice"))
        self.assertEqual(record.final_text, broken)
        self.assert_recordable(record)
        # No marker at all: the grader takes the file as a bare region.
        bare = "theorem toy_ok : True := trivial\n"
        record, api, grader = self.run_script(script(bare))
        self.assertEqual(record.checker_calls, 1)
        self.assertEqual(record.final_text, bare)

    def test_file_tools(self) -> None:
        script = [
            responses_reply(
                [
                    r_call("read", {"path": "../../etc/passwd"}, "a"),
                    r_call("read", {"path": "/etc/passwd"}, "b"),
                    r_call(
                        "edit",
                        {"path": "Task.lean", "old_text": "by\n  sorry", "new_text": "x"},
                        "c",
                    ),
                    r_call(
                        "edit",
                        {
                            "path": "Task.lean",
                            "old_text": (
                                "\ntheorem toy_not_ok : ¬ Holds toySpec toy := by\n  sorry\n"
                            ),
                            "new_text": "",
                        },
                        "d",
                    ),
                    r_call(
                        "edit",
                        {"path": "Task.lean", "old_text": "by\n  sorry", "new_text": "by\n  simp"},
                        "e",
                    ),
                    r_call("read", {"path": "Task.lean", "offset": 7, "limit": 2}, "f"),
                    r_call("write", {"path": "notes/plan.txt", "content": "idea"}, "g"),
                    r_call("read", {"path": "LHL/Core.lean"}, "h"),
                    {"type": "function_call", "call_id": "i", "name": "read", "arguments": "{bad"},
                ]
            ),
            responses_reply([r_text("done")]),
        ]
        record, api, _ = self.run_script(script)
        got = outputs(api.requests[1])
        self.assertIn("outside the working directory", got[0])
        self.assertIn("outside the working directory", got[1])
        self.assertIn("occurs 2 times", got[2])
        self.assertEqual(got[3:5], ["edited Task.lean", "edited Task.lean"])
        self.assertEqual(got[5], "-- !task @start\ntheorem toy_ok : Holds toySpec toy := by")
        self.assertEqual(got[6], "wrote 4 bytes to notes/plan.txt")
        self.assertIn("the trusted core", got[7])
        self.assertIn("not a JSON object", got[8])
        self.assertEqual((record.verdict, record.proved), ("pass", "ok"))

    def test_messages_wire(self) -> None:
        script = [
            messages_reply(
                [m_text("Writing."), m_tool("write", {"path": "Task.lean", "content": solved()})]
            ),
            messages_reply([m_text("Done.")]),
        ]
        record, api, _ = self.run_script(script, wire="messages")
        self.assertEqual(
            (record.verdict, record.wire, record.stop), ("pass", "messages", "submitted")
        )
        self.assertEqual(
            record.tokens.to_json(), {"in": 214, "out": 20, "cached_in": 160, "reasoning": None}
        )
        self.assertEqual(api.requests[0].headers["x-api-key"], SECRET)
        result = api.requests[1].body["messages"][-1]["content"][0]
        self.assertEqual(result["type"], "tool_result")

    def test_trajectory(self) -> None:
        reasoning = {
            "type": "reasoning", "id": "rs_1", "encrypted_content": "OPAQUE-BLOB",
            "summary": [{"type": "summary_text", "text": "Plan: write the proof."}],
        }  # fmt: skip
        script = [
            responses_reply([reasoning, r_call("write", {"path": "Task.lean", "content": solved()})]),
            responses_reply([r_call("check", {}, "c2")]),
            responses_reply([r_text("Done.")]),
        ]
        plain, _, _ = self.run_script(script)
        self.assertIsNone(plain.trajectory_data)  # off by default
        record, _, _ = self.run_script(script, trajectory=True)
        data = record.trajectory_data
        assert data is not None
        self.assertEqual(data["schema"], "lhl-trajectory/1")
        kinds = [e["kind"] for e in data["events"]]
        self.assertEqual(kinds, ["prompt", "reply", "tool", "reply", "tool", "reply", "end"])
        first = data["events"][1]
        self.assertEqual(first["reasoning"], ["Plan: write the proof."])
        self.assertEqual(first["calls"][0]["name"], "write")
        self.assertEqual(first["usage"]["in"], 100)
        check = data["events"][4]
        self.assertEqual(check["name"], "check")
        self.assertTrue(check["output"].startswith("verdict: pass (proved ok)"))
        self.assertEqual(data["events"][-1]["stop"], "submitted")
        self.assertNotIn("OPAQUE-BLOB", json.dumps(data))
        self.assertNotIn(SECRET, json.dumps(data))
        # Written beside the record, named in it; the default record has no such field.
        written = records.write(self.base / "runs", record)
        line = json.loads(written.read_text().splitlines()[-1])
        self.assertEqual(set(line) - {"diagnostics"}, PROTOCOL_FIELDS | {"trajectory"})
        self.assertEqual(line["trajectory"], "trajectories/test-model/refine@25/opsem/toy.toy.s0.a1.json.gz")
        stored = trajectory.load(self.base / "runs" / line["trajectory"])
        self.assertEqual(stored, data)
        shown = trajectory.render(stored)
        self.assertIn("-- reasoning", shown)
        self.assertIn("Plan: write the proof.", shown)
        self.assertIn("-- result check", shown)
        self.assertIn("== end at", shown)

    def test_trajectory_messages_wire(self) -> None:
        script = [
            messages_reply([
                {"type": "thinking", "thinking": "Think first.", "signature": "SIG-BLOB"},
                m_tool("write", {"path": "Task.lean", "content": solved()}),
            ]),
            messages_reply([m_text("Done.")]),
        ]  # fmt: skip
        record, _, _ = self.run_script(script, wire="messages", trajectory=True)
        data = record.trajectory_data
        assert data is not None
        self.assertEqual(data["events"][1]["reasoning"], ["Think first."])
        self.assertNotIn("SIG-BLOB", json.dumps(data))

    def _budget_spent(self) -> records.AttemptRecord:
        """An attempt that spends its one check on a wrong file, then asks again."""
        script = [
            responses_reply([r_call("check", {}, "c1")]),
            responses_reply([r_call("check", {}, "c2")]),
        ]
        record, _, _ = self.run_script(script, limits=Limits(bash=False, k=1), trajectory=True)
        self.assertEqual((record.verdict, record.stop, record.checker_calls), ("cheat", "checker_budget", 1))
        assert record.resume_state is not None
        return record

    def _extend(self, parent: records.AttemptRecord, res: Any) -> tuple[records.AttemptRecord, FakeAPI]:
        script = [
            responses_reply([r_call("write", {"path": "Task.lean", "content": solved()}, "c3")]),
            responses_reply([r_call("check", {}, "c4")]),
            responses_reply([r_text("Done.")]),
        ]
        record, api, _ = self.run_script(script, limits=Limits(bash=False, k=3), trajectory=True, resume=res)
        return record, api

    def test_resume_exact(self) -> None:
        from lhlrun import resume as resume_mod
        parent = self._budget_spent()
        st = parent.resume_state
        assert st is not None and parent.trajectory_data is not None
        res = resume_mod.Resume(
            mode="exact", system=st["system"], history=st["history"], task_file=st["task_file"],
            checks=parent.checker_calls, turns=parent.turns, lean_s=parent.lean_s, wall_s=parent.wall_s,
            tokens=parent.tokens.to_json(), events=parent.trajectory_data["events"],
            notice="Your check budget is raised to 3 checks (2 left).",
            parent={"condition": "refine@1", "sample": 0, "attempt": 1, "prompt": parent.provenance.prompt},
        )  # fmt: skip
        record, api = self._extend(parent, res)
        self.assertEqual((record.verdict, record.stop), ("pass", "submitted"))
        self.assertEqual(record.checker_calls, 2)  # 1 before + 1 now
        self.assertEqual(record.turns, parent.turns + 3)
        self.assertEqual(record.tokens.in_, parent.tokens.in_ + 300)
        self.assertEqual((record.resume, record.extends["condition"]), ("exact", "refine@1"))
        self.assertTrue(record.provenance.prompt.endswith("+extend"))
        # The first new request continues the old conversation, then the notice.
        first = api.requests[0].body
        self.assertEqual(first["instructions"], st["system"])
        items = first["input"]
        self.assertEqual(items[: len(st["history"])], st["history"])
        self.assertEqual(items[-1]["content"][0]["text"], "Your check budget is raised to 3 checks (2 left).")
        kinds = [e["kind"] for e in (record.trajectory_data or {})["events"]]
        self.assertIn("extend", kinds)
        self.assertEqual(kinds[0], "prompt")
        self.assertEqual(kinds.count("end"), 1)
        line = json.loads(records.write(self.base / "runs", record).read_text().splitlines()[-1])
        self.assertEqual(line["resume"], "exact")
        self.assertTrue((self.base / "runs" / "resume" / line["trajectory"].partition("/")[2]).exists())

    def test_resume_lossy_from_events(self) -> None:
        from lhlrun import resume as resume_mod
        parent = self._budget_spent()
        events = (parent.trajectory_data or {})["events"]
        system, history = resume_mod.history_from_events("responses", events)
        self.assertEqual([i.get("type", "user") for i in history],
                         ["user", "function_call", "function_call_output", "function_call", "function_call_output"])
        task_file = resume_mod.task_file_from_events(self.task.template_text(), events, parent.final_text)
        self.assertEqual(tasks.extract_region(task_file), parent.final_text)
        res = resume_mod.Resume(mode="lossy", system=system, history=history, task_file=task_file,
                                checks=1, turns=parent.turns, events=events, notice="More checks.")
        record, _ = self._extend(parent, res)
        self.assertEqual((record.verdict, record.resume), ("pass", "lossy"))

    def test_close_open_calls(self) -> None:
        from lhlrun import resume as resume_mod
        h: list[dict[str, Any]] = [{"type": "function_call", "call_id": "x", "name": "check", "arguments": "{}"}]
        resume_mod.close_open_calls("responses", h)
        self.assertEqual(h[-1], {"type": "function_call_output", "call_id": "x", "output": resume_mod.NOT_RUN})
        m: list[dict[str, Any]] = [{"role": "assistant", "content": [{"type": "tool_use", "id": "t", "name": "check", "input": {}}]}]
        resume_mod.close_open_calls("messages", m)
        resume_mod.add_user_text("messages", m, "hi")
        self.assertEqual(m[-1]["role"], "user")
        self.assertEqual([b["type"] for b in m[-1]["content"]], ["tool_result", "text"])

    # ------------------------------------------------------------- refusals

    def test_missing_arm_fails_before_any_call(self) -> None:
        grader = StubGrader()
        with FakeAPI([]) as api, self.assertRaises(prompts.PromptError):
            run_attempt(
                task=self.task,
                arm="nosuch",
                grader=grader,
                model_cfg=ModelConfig("responses", "m", api.url, use_env_proxy=False),
                limits=NO_BASH,
                root=self.root,
            )
        self.assertEqual(api.requests, [])

    def test_bash_without_bwrap_fails_before_any_call(self) -> None:
        with FakeAPI([]) as api, self.assertRaises(SandboxUnavailable):
            run_attempt(
                task=self.task,
                arm="opsem",
                grader=StubGrader(),
                model_cfg=ModelConfig("responses", "m", api.url, use_env_proxy=False),
                limits=Limits(),
                sandbox=Sandbox(bwrap="no-such-bwrap-binary"),
                root=self.root,
            )
        self.assertEqual(api.requests, [])

    def test_mock_adapter(self) -> None:
        answers = self.base / "mock" / "toy" / "opsem"
        answers.mkdir(parents=True)
        (answers / "toy.lean").write_text(solved())
        with mock.patch.dict(os.environ, {"LHL_MOCK_DIR": str(self.base / "mock")}):
            record = run_attempt(
                task=self.task, arm="opsem", grader=StubGrader(), adapter="mock", root=self.root
            )
        self.assertEqual((record.verdict, record.adapter, record.tokens.in_), ("pass", "mock", 0))
        record = run_attempt(
            task=self.task, arm="opsem", grader=StubGrader(), adapter="mock", root=self.root
        )
        self.assertEqual(record.verdict, "cheat")


@unittest.skipUnless(bwrap_works(), "bwrap cannot create a sandbox here")
class BashToolTest(_Base):
    def test_bash_is_sandboxed(self) -> None:
        listener = socket.create_server(("127.0.0.1", 0))
        self.addCleanup(listener.close)
        port = listener.getsockname()[1]
        command = (
            "echo made > made.txt && cat made.txt; "
            "command -v lean lake elan || echo nolean; "
            "test -e $HOME/.elan && echo elan-visible || echo no-elan; "
            "head -1 LHL/Core.lean; "
            f"(exec 3<>/dev/tcp/127.0.0.1/{port}) 2>/dev/null && echo net || echo nonet; "
            "env | grep -c LHL_TEST_API_KEY"
        )
        script = [
            responses_reply([r_call("bash", {"command": command})]),
            responses_reply([r_call("bash", {"command": "sleep 5", "timeout": 1}, "c2")]),
            responses_reply([r_text("done")]),
        ]
        sandbox = Sandbox(memory_cap="none")
        record, api, _ = self.run_script(script, limits=Limits(), sandbox=sandbox)
        first = outputs(api.requests[1])[0]
        for expected in (
            "made",
            "nolean",
            "no-elan",
            "the trusted core",
            "nonet",
            "0\n[exit status 1]",
        ):
            self.assertIn(expected, first)
        self.assertIn("[killed after 1 s (timeout)]", outputs(api.requests[2])[-1])
        self.assertIn("bash", tool_names(api.requests[0]))
        self.assertTrue(record.provenance.sandbox.startswith("bubblewrap"))


if __name__ == "__main__":
    unittest.main()


class CliIntegrationTest(unittest.TestCase):
    """``cli run`` reaches ``harness.run_attempt`` with its keyword contract."""

    def test_cli_run_mock_adapter(self) -> None:  # through lhlrun.sweep
        import argparse
        import contextlib
        import io

        from lhlrun import cli
        from lhlrun.grade import Grader
        from tests.fakes import make_install, region

        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            inst = make_install(base)
            answers = base / "mock" / "toy" / "opsem"
            answers.mkdir(parents=True)
            (answers / "toy.lean").write_text(
                region("theorem toy_ok : True := trivial -- FAKE_PASS_OK")
            )
            grader = Grader(inst.cfg, Sandbox.unconfined_for_tests())
            args = argparse.Namespace(
                command="run", arm="opsem", family="toy", model="mock", tasks=None, samples=2,
                budget=25, adapter="mock", wire=None, parallel=2, lean_slots=1, retries=0,
                run_id="rid", runs_dir=str(base / "runs"), force=False,
            )  # fmt: skip
            env = {"LHL_MOCK_DIR": str(base / "mock")}
            with (
                mock.patch.object(cli, "Grader", lambda cfg, **_: grader),
                mock.patch.dict(os.environ, env),
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
            ):
                rc = cli.cmd_sweep(args, inst.cfg)
            self.assertEqual(rc, 0)
            lines = records.read(base / "runs" / "rid")
            self.assertEqual([r["verdict"] for r in lines], ["pass", "pass"])
            self.assertEqual({r["adapter"] for r in lines}, {"mock"})
            self.assertEqual(lines[0]["provenance"]["library_sha"], "libsha")
