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

"""A scripted local HTTP server standing in for a model API, and reply builders.

Each POST pops the next scripted response; every request is recorded (path,
lower-cased headers, parsed JSON body). Binds 127.0.0.1 on a free port.
"""

from __future__ import annotations

import json
import logging
import threading
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any

# Retries log warnings; keep them out of the test output (assertLogs still sees them).
logging.getLogger("lhlrun").addHandler(logging.NullHandler())


@dataclass
class Scripted:
    """One response: status, JSON body, headers, and a delay before answering."""

    body: Any = None
    status: int = 200
    headers: dict[str, str] = field(default_factory=dict)
    delay_s: float = 0.0


@dataclass
class Recorded:
    path: str
    headers: dict[str, str]
    body: dict[str, Any]


Responder = Scripted | Callable[[Recorded], Scripted]


class FakeAPI:
    """Use as a context manager; ``url`` is the base URL (ends in ``/v1``)."""

    def __init__(self, script: Sequence[Responder]) -> None:
        self.script: list[Responder] = list(script)
        self.requests: list[Recorded] = []
        self._lock = threading.Lock()
        api = self

        class Handler(BaseHTTPRequestHandler):
            def do_POST(self) -> None:
                length = int(self.headers.get("content-length") or 0)
                raw = self.rfile.read(length)
                record = Recorded(
                    self.path,
                    {k.lower(): v for k, v in self.headers.items()},
                    json.loads(raw) if raw else {},
                )
                with api._lock:
                    api.requests.append(record)
                    nxt = api.script.pop(0) if api.script else None
                if nxt is None:
                    answer = Scripted({"error": {"message": "script exhausted"}}, 500)
                elif isinstance(nxt, Scripted):
                    answer = nxt
                else:
                    answer = nxt(record)
                if answer.delay_s:
                    time.sleep(answer.delay_s)
                data = json.dumps(answer.body).encode("utf-8")
                try:
                    self.send_response(answer.status)
                    self.send_header("content-type", "application/json")
                    self.send_header("content-length", str(len(data)))
                    for key, value in answer.headers.items():
                        self.send_header(key, value)
                    self.end_headers()
                    self.wfile.write(data)
                except (BrokenPipeError, ConnectionResetError):
                    pass

            def log_message(self, format: str, *args: object) -> None:
                return

        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.server.daemon_threads = True
        self.thread = threading.Thread(
            target=self.server.serve_forever, kwargs={"poll_interval": 0.02}, daemon=True
        )

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self.server.server_address[1]}/v1"

    def __enter__(self) -> FakeAPI:
        self.thread.start()
        return self

    def __exit__(self, *exc: object) -> None:
        self.server.shutdown()
        self.server.server_close()


# --------------------------------------------------------------- /v1/responses


def r_call(name: str, arguments: dict[str, Any], call_id: str = "c1") -> dict[str, Any]:
    return {
        "type": "function_call",
        "id": f"fc_{call_id}",
        "call_id": call_id,
        "name": name,
        "arguments": json.dumps(arguments),
    }


def r_text(text: str) -> dict[str, Any]:
    return {
        "type": "message",
        "role": "assistant",
        "content": [{"type": "output_text", "text": text}],
    }


def r_reasoning() -> dict[str, Any]:
    return {"type": "reasoning", "id": "rs_1", "summary": []}


def responses_reply(
    items: list[dict[str, Any]],
    *,
    inp: int = 100,
    out: int = 10,
    cached: int = 0,
    reasoning: int | None = 5,
    status: str = "completed",
    incomplete: str | None = None,
) -> Scripted:
    usage: dict[str, Any] = {
        "input_tokens": inp,
        "input_tokens_details": {"cached_tokens": cached},
        "output_tokens": out,
    }
    if reasoning is not None:
        usage["output_tokens_details"] = {"reasoning_tokens": reasoning}
    body: dict[str, Any] = {
        "id": "resp_1",
        "object": "response",
        "model": "test-model-served",
        "status": status,
        "output": items,
        "usage": usage,
    }
    if incomplete is not None:
        body["incomplete_details"] = {"reason": incomplete}
    return Scripted(body)


# --------------------------------------------------------------- /v1/messages


def m_tool(name: str, arguments: dict[str, Any], call_id: str = "tu1") -> dict[str, Any]:
    return {"type": "tool_use", "id": call_id, "name": name, "input": arguments}


def m_text(text: str) -> dict[str, Any]:
    return {"type": "text", "text": text}


def messages_reply(
    blocks: list[dict[str, Any]],
    *,
    stop_reason: str | None = None,
    inp: int = 7,
    out: int = 10,
    read: int = 80,
    written: int = 20,
) -> Scripted:
    if stop_reason is None:
        has_tool = any(block.get("type") == "tool_use" for block in blocks)
        stop_reason = "tool_use" if has_tool else "end_turn"
    return Scripted(
        {
            "id": "msg_1",
            "type": "message",
            "role": "assistant",
            "model": "test-claude-served",
            "content": blocks,
            "stop_reason": stop_reason,
            "usage": {
                "input_tokens": inp,
                "cache_read_input_tokens": read,
                "cache_creation_input_tokens": written,
                "output_tokens": out,
            },
        }
    )


def error(status: int, message: str = "boom", code: str | None = None) -> Scripted:
    body: dict[str, Any] = {"error": {"message": message, "type": "error"}}
    if code is not None:
        body["error"]["code"] = code
    return Scripted(body, status)
