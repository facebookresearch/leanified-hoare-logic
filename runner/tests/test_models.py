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

"""lhlrun.models against fake servers for both wires (offline)."""

from __future__ import annotations

import json
import os
import unittest
from typing import Any
from unittest import mock

from lhlrun.models import (
    ANTHROPIC_VERSION,
    GlobalBackoff,
    ModelClient,
    ModelConfig,
    ModelError,
    ToolCall,
    ToolSpec,
    Usage,
    messages_usage,
    responses_usage,
)
from tests.fakeapi import (
    FakeAPI,
    Scripted,
    error,
    m_text,
    m_tool,
    messages_reply,
    r_call,
    r_reasoning,
    r_text,
    responses_reply,
)

KEY_ENV = "LHL_TEST_API_KEY"
SECRET = "sk-test-secret-0123456789"

TOOL = ToolSpec(
    "read",
    "Read a file.",
    {
        "type": "object",
        "properties": {"path": {"type": "string"}},
        "required": ["path"],
        "additionalProperties": False,
    },
)


def config(api: FakeAPI, wire: str = "responses", **overrides: Any) -> ModelConfig:
    fields: dict[str, Any] = {
        "wire": wire,
        "model": "test-model",
        "base_url": api.url,
        "key_env": KEY_ENV,
        "use_env_proxy": False,
        "max_retries": 3,
        "backoff_base_s": 0.01,
        "request_timeout_s": 5.0,
    }
    fields.update(overrides)
    return ModelConfig(**fields)


class FakeSleep:
    def __init__(self) -> None:
        self.waits: list[float] = []

    def __call__(self, seconds: float) -> None:
        self.waits.append(seconds)


def client(cfg: ModelConfig, sleep: FakeSleep | None = None, **kw: Any) -> ModelClient:
    return ModelClient(
        cfg, backoff=kw.pop("backoff", GlobalBackoff()), sleep=sleep or FakeSleep(), **kw
    )


class KeyedTest(unittest.TestCase):
    def setUp(self) -> None:
        patcher = mock.patch.dict(os.environ, {KEY_ENV: SECRET})
        patcher.start()
        self.addCleanup(patcher.stop)


class ResponsesWireTest(KeyedTest):
    def test_tool_round_trip_and_tokens(self) -> None:
        script = [
            responses_reply(
                [r_reasoning(), r_call("read", {"path": "Task.lean"}, "call_7")],
                inp=100,
                out=20,
                cached=40,
                reasoning=12,
            ),
            responses_reply([r_text("done")], inp=150, out=5, cached=100, reasoning=3),
        ]
        with FakeAPI(script) as api:
            c = client(config(api, reasoning_effort="high", max_output_tokens=4000))
            conv = c.start("SYSTEM", "USER")
            reply = c.send(conv, [TOOL])
            self.assertEqual(
                reply.calls,
                [ToolCall("call_7", "read", {"path": "Task.lean"}, '{"path": "Task.lean"}')],
            )
            self.assertIsNone(reply.stop)
            c.add_results(conv, [(reply.calls[0], "file text")])
            reply2 = c.send(conv, [TOOL])
            self.assertEqual(reply2.text, "done")
            self.assertEqual(reply2.calls, [])
        first, second = api.requests
        self.assertEqual(first.path, "/v1/responses")
        self.assertEqual(first.headers["authorization"], f"Bearer {SECRET}")
        body = first.body
        self.assertEqual(body["model"], "test-model")
        self.assertEqual(body["instructions"], "SYSTEM")
        self.assertEqual(body["input"][0]["content"][0], {"type": "input_text", "text": "USER"})
        self.assertEqual(body["tools"][0]["type"], "function")
        self.assertEqual(body["tools"][0]["parameters"], dict(TOOL.parameters))
        self.assertEqual(body["reasoning"], {"effort": "high"})
        self.assertEqual(body["max_output_tokens"], 4000)
        self.assertNotIn("temperature", body)
        # The history replays the reasoning item and the call, then the result.
        kinds = [item.get("type", item.get("role")) for item in second.body["input"]]
        self.assertEqual(kinds, ["user", "reasoning", "function_call", "function_call_output"])
        self.assertEqual(
            second.body["input"][-1],
            {"type": "function_call_output", "call_id": "call_7", "output": "file text"},
        )
        for request in api.requests:
            self.assertNotIn(SECRET, json.dumps(request.body))
        self.assertEqual(c.usage, Usage(250, 25, 140, 15))
        self.assertEqual(
            c.usage.as_record(), {"in": 250, "out": 25, "cached_in": 140, "reasoning": 15}
        )
        self.assertEqual(c.calls, 2)
        self.assertEqual(c.served_models, ["test-model-served"])
        self.assertGreater(c.model_s, 0.0)
        self.assertEqual(c.retries, [])

    def test_store_false_asks_for_encrypted_reasoning(self) -> None:
        with FakeAPI([responses_reply([r_text("x")])]) as api:
            c = client(config(api, store=False, temperature=0.5))
            c.send(c.start("s", "u"))
        body = api.requests[0].body
        self.assertIs(body["store"], False)
        self.assertEqual(body["include"], ["reasoning.encrypted_content"])
        self.assertEqual(body["temperature"], 0.5)
        self.assertNotIn("tools", body)

    def test_incomplete_is_max_output_tokens(self) -> None:
        reply = responses_reply([], status="incomplete", incomplete="max_output_tokens")
        with FakeAPI([reply]) as api:
            c = client(config(api))
            got = c.send(c.start("s", "u"))
        self.assertEqual(got.stop, "max_output_tokens")
        self.assertEqual(c.usage.input, 100)

    def test_refusal_and_content_filter(self) -> None:
        refusal = {"type": "message", "content": [{"type": "refusal", "refusal": "no"}]}
        filtered = responses_reply([], status="incomplete", incomplete="content_filter")
        with FakeAPI([responses_reply([refusal]), filtered]) as api:
            c = client(config(api))
            self.assertEqual(c.send(c.start("s", "u")).stop, "refusal")
            self.assertEqual(c.send(c.start("s", "u")).stop, "refusal")

    def test_bad_arguments_are_none(self) -> None:
        call = {"type": "function_call", "call_id": "c", "name": "read", "arguments": "{oops"}
        with FakeAPI([responses_reply([call])]) as api:
            c = client(config(api))
            got = c.send(c.start("s", "u"), [TOOL])
        self.assertIsNone(got.calls[0].arguments)
        self.assertEqual(got.calls[0].raw, "{oops")


class MessagesWireTest(KeyedTest):
    def test_tool_round_trip_and_tokens(self) -> None:
        script = [
            messages_reply(
                [
                    {"type": "thinking", "thinking": "", "signature": "sig"},
                    m_text("Let me look."),
                    m_tool("read", {"path": "a"}, "tu_1"),
                    m_tool("read", {"path": "b"}, "tu_2"),
                ],
                inp=10,
                out=30,
                read=0,
                written=500,
            ),
            messages_reply([m_text("done")], inp=3, out=4, read=500, written=60),
        ]
        thinking = {"type": "enabled", "budget_tokens": 2048}
        with FakeAPI(script) as api:
            c = client(config(api, "messages", reasoning_effort="xhigh", thinking=thinking))
            conv = c.start("SYSTEM", "USER")
            reply = c.send(conv, [TOOL])
            self.assertEqual([call.id for call in reply.calls], ["tu_1", "tu_2"])
            self.assertEqual(reply.text, "Let me look.")
            c.add_results(conv, [(reply.calls[0], "A"), (reply.calls[1], "B")])
            final = c.send(conv, [TOOL])
            self.assertEqual(final.text, "done")
        first, second = api.requests
        self.assertEqual(first.path, "/v1/messages")
        self.assertEqual(first.headers["x-api-key"], SECRET)
        self.assertEqual(first.headers["anthropic-version"], ANTHROPIC_VERSION)
        self.assertNotIn("authorization", first.headers)
        body = first.body
        self.assertEqual(body["system"], "SYSTEM")
        self.assertEqual(body["max_tokens"], 16_000)
        self.assertEqual(body["tools"][0]["input_schema"], dict(TOOL.parameters))
        self.assertNotIn("parameters", body["tools"][0])
        self.assertEqual(body["output_config"], {"effort": "xhigh"})
        self.assertEqual(body["thinking"], thinking)
        self.assertEqual(body["cache_control"], {"type": "ephemeral"})
        messages = second.body["messages"]
        self.assertEqual([m["role"] for m in messages], ["user", "assistant", "user"])
        # The assistant turn goes back whole, thinking block and signature included.
        self.assertEqual(messages[1]["content"][0]["signature"], "sig")
        # Both results in one user message, in call order.
        self.assertEqual(
            messages[2]["content"],
            [
                {"type": "tool_result", "tool_use_id": "tu_1", "content": "A"},
                {"type": "tool_result", "tool_use_id": "tu_2", "content": "B"},
            ],
        )
        for request in api.requests:
            self.assertNotIn(SECRET, json.dumps(request.body))
        # in = input + cache reads + cache writes; cached_in = cache reads.
        self.assertEqual(c.usage, Usage(10 + 500 + 3 + 500 + 60, 34, 500, None))
        self.assertEqual(c.usage.as_record()["reasoning"], None)

    def test_stop_reasons(self) -> None:
        script = [
            messages_reply([m_text("trunc")], stop_reason="max_tokens"),
            Scripted(
                {
                    **messages_reply([], stop_reason="refusal").body,
                    "stop_details": {"category": "cyber"},
                }
            ),
            messages_reply([], stop_reason="model_context_window_exceeded"),
            messages_reply([], stop_reason="pause_turn"),
        ]
        with FakeAPI(script) as api:
            c = client(config(api, "messages", prompt_cache=False, max_output_tokens=99))
            stops = [c.send(c.start("s", "u")).stop for _ in range(4)]
        self.assertEqual(stops, ["max_output_tokens", "refusal", "context_length", "http_error"])
        self.assertNotIn("cache_control", api.requests[0].body)
        self.assertEqual(api.requests[0].body["max_tokens"], 99)


class RetryTest(KeyedTest):
    def test_5xx_then_success(self) -> None:
        script = [error(503), error(529), responses_reply([r_text("ok")])]
        sleep = FakeSleep()
        with FakeAPI(script) as api:
            c = client(config(api), sleep)
            self.assertEqual(c.send(c.start("s", "u")).text, "ok")
        self.assertEqual([e.kind for e in c.retries], ["503", "529"])
        self.assertEqual(len(sleep.waits), 2)
        self.assertEqual(len(api.requests), 3)
        self.assertEqual(c.calls, 1)
        self.assertEqual(c.usage.input, 100)

    def test_429_honours_retry_after_and_pauses_everyone(self) -> None:
        shared = GlobalBackoff()
        script = [
            Scripted({"error": {"message": "slow down"}}, 429, {"Retry-After": "7"}),
            responses_reply([r_text("a")]),
            responses_reply([r_text("b")]),
        ]
        with FakeAPI(script) as api:
            sleep_a, sleep_b = FakeSleep(), FakeSleep()
            a = client(config(api), sleep_a, backoff=shared)
            b = client(config(api), sleep_b, backoff=shared)
            self.assertEqual(a.send(a.start("s", "u")).text, "a")
            self.assertEqual(b.send(b.start("s", "u")).text, "b")
        self.assertEqual(a.retries[0].kind, "429")
        self.assertEqual(a.retries[0].wait_s, 7.0)
        self.assertAlmostEqual(sleep_a.waits[0], 7.0, delta=0.5)
        # The other client waits on the same pause before its first request.
        self.assertEqual(len(sleep_b.waits), 1)
        self.assertGreater(sleep_b.waits[0], 6.0)
        self.assertEqual(b.retries, [])

    def test_429_exhausted_is_rate_limit(self) -> None:
        with FakeAPI([error(429)] * 4) as api:
            c = client(config(api, max_retries=3, pause_on_overload=False))
            with self.assertRaises(ModelError) as caught:
                c.send(c.start("s", "u"))
        self.assertEqual(caught.exception.kind, "rate_limit")
        self.assertEqual(caught.exception.status, 429)
        self.assertEqual(len(api.requests), 4)
        self.assertEqual(len(c.retries), 3)

    def test_timeout_is_retried(self) -> None:
        script = [
            Scripted(responses_reply([r_text("late")]).body, delay_s=1.0),
            responses_reply([r_text("ok")]),
        ]
        with FakeAPI(script) as api:
            c = client(config(api, request_timeout_s=0.3))
            self.assertEqual(c.send(c.start("s", "u")).text, "ok")
        self.assertEqual([e.kind for e in c.retries], ["timeout"])

    def test_deadline_stops_retries(self) -> None:
        with FakeAPI([error(502), responses_reply([r_text("never")])]) as api:
            c = client(config(api))
            with self.assertRaises(ModelError) as caught:
                c.send(c.start("s", "u"), deadline=c.clock() + 5.0)
        self.assertEqual(caught.exception.kind, "http_error")
        self.assertEqual(len(api.requests), 1)

    def test_overload_waits_move_the_deadline(self) -> None:
        # 503 means the server is overloaded: its waits stop the attempt's
        # clock, so they neither need deadline room nor use max_retries.
        script = [error(503)] * 5 + [responses_reply([r_text("ok")])]
        sleep = FakeSleep()
        with FakeAPI(script) as api:
            c = client(config(api, max_retries=1), sleep)
            self.assertEqual(c.send(c.start("s", "u"), deadline=c.clock() + 5.0).text, "ok")
        self.assertEqual(len(c.retries), 5)
        self.assertAlmostEqual(c.overload_wait_s, sum(sleep.waits))
        self.assertGreater(c.overload_wait_s, 0.0)

    def test_overload_wait_budget(self) -> None:
        with FakeAPI([error(503), responses_reply([r_text("never")])]) as api:
            c = client(config(api, max_overload_wait_s=0.0))
            with self.assertRaises(ModelError) as caught:
                c.send(c.start("s", "u"))
        self.assertIn("overload wait budget", caught.exception.detail)
        self.assertEqual(len(api.requests), 1)

    def test_overload_counted_when_pause_is_off(self) -> None:
        with FakeAPI([error(503), responses_reply([r_text("never")])]) as api:
            c = client(config(api, pause_on_overload=False))
            with self.assertRaises(ModelError):
                c.send(c.start("s", "u"), deadline=c.clock() + 5.0)
        self.assertEqual(len(api.requests), 1)

    def test_context_overflow_is_not_retried(self) -> None:
        overflow_openai = error(400, "too long", "context_length_exceeded")
        overflow_anthropic = error(400, "prompt is too long: 1012345 tokens > 1000000 maximum")
        with FakeAPI([overflow_openai, overflow_anthropic]) as api:
            for wire in ("responses", "messages"):
                c = client(config(api, wire))
                with self.assertRaises(ModelError) as caught:
                    c.send(c.start("s", "u"))
                self.assertEqual(caught.exception.kind, "context_length")
                self.assertEqual(c.retries, [])
        self.assertEqual(len(api.requests), 2)

    def test_client_errors_are_not_retried(self) -> None:
        with FakeAPI([error(401, "bad key")]) as api:
            c = client(config(api))
            with self.assertRaises(ModelError) as caught:
                c.send(c.start("s", "u"))
        self.assertEqual(caught.exception.kind, "http_error")
        self.assertEqual(caught.exception.status, 401)
        self.assertEqual(len(api.requests), 1)

    def test_unreadable_body_is_retried(self) -> None:
        with FakeAPI([Scripted(["not", "an", "object"]), responses_reply([r_text("ok")])]) as api:
            c = client(config(api))
            self.assertEqual(c.send(c.start("s", "u")).text, "ok")
        self.assertEqual([e.kind for e in c.retries], ["bad_response"])

    def test_retries_are_logged(self) -> None:
        with (
            FakeAPI([error(502), responses_reply([r_text("ok")])]) as api,
            self.assertLogs("lhlrun.models", "WARNING") as logs,
        ):
            c = client(config(api))
            c.send(c.start("s", "u"))
        self.assertIn("retry 1/3", logs.output[0])


class ConfigTest(unittest.TestCase):
    def test_from_env(self) -> None:
        env = {
            "LHL_WIRE": "messages",
            "LHL_MODEL": "claude-x",
            "LHL_API_KEY": SECRET,
            "LHL_REASONING_EFFORT": "high",
            "LHL_THINKING_BUDGET": "4096",
            "LHL_MAX_OUTPUT_TOKENS": "20000",
        }
        cfg = ModelConfig.from_env(env)
        self.assertEqual(cfg.wire, "messages")
        self.assertEqual(cfg.base_url, "https://api.anthropic.com/v1")
        self.assertEqual(cfg.api_host, "api.anthropic.com")
        self.assertEqual(cfg.thinking, {"type": "enabled", "budget_tokens": 4096})
        self.assertEqual(cfg.max_output_tokens, 20000)
        self.assertNotIn(SECRET, repr(cfg))
        responses = ModelConfig.from_env(
            {"LHL_MODEL": "gpt-x", "LHL_API_BASE": "https://example.org/v1"}
        )
        self.assertEqual((responses.wire, responses.api_host), ("responses", "example.org"))
        adaptive = ModelConfig.from_env(
            {"LHL_MODEL": "m", "LHL_WIRE": "messages", "LHL_THINKING": '{"type": "adaptive"}'}
        )
        self.assertEqual(adaptive.thinking, {"type": "adaptive"})

    def test_bad_config(self) -> None:
        with self.assertRaises(ValueError):
            ModelConfig.from_env({"LHL_MODEL": "m", "LHL_WIRE": "chat"})
        with self.assertRaises(ValueError):
            ModelConfig.from_env({})
        with self.assertRaises(ValueError):
            ModelConfig("responses", "m", "ftp://x")

    def test_usage_readers(self) -> None:
        self.assertEqual(
            responses_usage({"prompt_tokens": 3, "completion_tokens": 4}), Usage(3, 4, 0, None)
        )
        self.assertEqual(messages_usage({"input_tokens": 1}), Usage(1, 0, 0, None))
        self.assertEqual(responses_usage(None), Usage())
        self.assertEqual((Usage(reasoning=None) + Usage(reasoning=2)).reasoning, 2)


if __name__ == "__main__":
    unittest.main()
