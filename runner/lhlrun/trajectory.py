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

"""Attempt trajectories (opt-in, ``--trajectories``; PROTOCOL §5).

By default nothing of the conversation is kept. With ``--trajectories`` the
harness records, per attempt, a wire-independent event list:

- ``prompt``: the system prompt and the first user message;
- ``reply``: one per model turn: elapsed time, usage, the text, the reasoning
  the provider returned in clear (summaries, thinking blocks; never the
  encrypted reasoning items) and the tool calls with their raw arguments;
- ``tool``: one per tool call: its result as shown to the model, and how long
  it took;
- ``end``: the stop reason and its detail;
- ``extend`` (attempts continued by ``lhlrun extend``): where the parent's
  events stop and the extension's begin, the resume mode, the new limits and
  the notice sent to the model.

`records.write` stores it gzipped under ``run_dir/trajectories/`` and names
the file in the record's ``trajectory`` field. ``python -m lhlrun show``
prints it (`render`).
"""

from __future__ import annotations

import gzip
import json
import time
from collections.abc import Sequence
from pathlib import Path
from typing import Any, Final

SCHEMA: Final = "lhl-trajectory/1"


def reasoning_of(items: Sequence[Any]) -> list[str]:
    """The reasoning text, in clear, of the history items one reply appended.

    ``/v1/responses``: ``reasoning`` items' ``summary`` (and ``content``, when a
    provider returns the text); ``/v1/messages``: ``thinking`` blocks of the
    assistant message. Encrypted content and signatures are never kept.
    """
    out: list[str] = []
    for item in items:
        if not isinstance(item, dict):
            continue
        if item.get("type") == "reasoning":
            for key in ("summary", "content"):
                for part in item.get(key) or []:
                    if isinstance(part, dict) and isinstance(part.get("text"), str):
                        out.append(part["text"])
        elif item.get("role") == "assistant":
            for block in item.get("content") or []:
                if isinstance(block, dict) and block.get("type") == "thinking":
                    text = block.get("thinking")
                    if isinstance(text, str) and text:
                        out.append(text)
    return out


class Recorder:
    """Collects the events of one attempt."""

    def __init__(self, *, wire: str, model: str, system: str, user: str) -> None:
        self.started = time.monotonic()
        self.wire = wire
        self.model = model
        self.events: list[dict[str, Any]] = [{"kind": "prompt", "system": system, "user": user}]

    def _t(self) -> float:
        return round(time.monotonic() - self.started, 3)

    def reply(
        self,
        turn: int,
        *,
        text: str,
        calls: Sequence[Any],
        usage: dict[str, Any],
        reasoning: list[str],
        stop: str | None,
        served_model: str | None,
    ) -> None:
        self.events.append({
            "kind": "reply", "turn": turn, "t_s": self._t(), "usage": usage,
            "served_model": served_model, "reasoning": reasoning, "text": text,
            "calls": [{"id": c.id, "name": c.name, "arguments": c.raw} for c in calls],
            "stop": stop,
        })  # fmt: skip

    def tool(self, turn: int, call: Any, output: str, dur_s: float) -> None:
        self.events.append({
            "kind": "tool", "turn": turn, "t_s": self._t(), "dur_s": round(dur_s, 3),
            "id": call.id, "name": call.name, "output": output,
        })  # fmt: skip

    def end(self, stop: str, detail: str = "") -> None:
        self.events.append({"kind": "end", "t_s": self._t(), "stop": stop, "detail": detail})

    def to_json(self) -> dict[str, Any]:
        return {"schema": SCHEMA, "wire": self.wire, "model": self.model, "events": self.events}


def encode(data: dict[str, Any]) -> bytes:
    return gzip.compress(json.dumps(data, ensure_ascii=False).encode("utf-8"), mtime=0)


def load(path: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(gzip.decompress(path.read_bytes()).decode("utf-8"))
    return data


def _clip(text: str, limit: int | None) -> str:
    if limit is None or len(text) <= limit:
        return text
    return text[:limit] + f"\n[... {len(text) - limit} more characters; --full shows all]"


def _indent(text: str) -> str:
    return "\n".join("    " + line for line in text.splitlines()) or "    (empty)"


def _arguments(raw: str, limit: int | None) -> str:
    try:
        args = json.loads(raw)
    except ValueError:
        return _clip(raw, limit)
    if not isinstance(args, dict):
        return _clip(raw, limit)
    parts = []
    for key, value in args.items():
        shown = value if isinstance(value, str) else json.dumps(value)
        if "\n" in shown:
            parts.append(f"{key}:\n{_indent(_clip(shown, limit))}")
        else:
            parts.append(f"{key}: {_clip(shown, limit)}")
    return "\n".join(parts)


def render(data: dict[str, Any], limit: int | None = 2000, prompt: bool = False) -> str:
    """A readable transcript. ``limit`` clips each block (``None``: no clip);
    the prompt is shown only with ``prompt``."""
    lines = [f"trajectory: model {data.get('model')}, wire {data.get('wire')}"]
    for ev in data.get("events", []):
        kind = ev.get("kind")
        if kind == "prompt":
            if prompt:
                lines.append("== system\n" + _indent(_clip(ev.get("system", ""), limit)))
                lines.append("== user\n" + _indent(_clip(ev.get("user", ""), limit)))
            else:
                lines.append(f"== prompt: {len(ev.get('user', ''))} characters (--prompt shows it)")
        elif kind == "reply":
            usage = ev.get("usage") or {}
            lines.append(
                f"== turn {ev.get('turn')} at {ev.get('t_s')}s "
                f"(in {usage.get('in')}, out {usage.get('out')}, reasoning {usage.get('reasoning')})"
            )
            for r in ev.get("reasoning") or []:
                lines.append("-- reasoning\n" + _indent(_clip(r, limit)))
            if ev.get("text"):
                lines.append("-- text\n" + _indent(_clip(ev["text"], limit)))
            for c in ev.get("calls") or []:
                lines.append(f"-- call {c.get('name')}\n" + _indent(_arguments(c.get("arguments", ""), limit)))
            if ev.get("stop"):
                lines.append(f"-- stop: {ev['stop']}")
        elif kind == "tool":
            lines.append(
                f"-- result {ev.get('name')} ({ev.get('dur_s')}s)\n" + _indent(_clip(ev.get("output", ""), limit))
            )
        elif kind == "extend":
            notice = f"; notice: {ev['notice']}" if ev.get("notice") else ""
            limits = ev.get("limits") or {}
            lines.append(f"== extended at {ev.get('t_s')}s ({ev.get('mode')} resume; k {limits.get('k')}, "
                         f"wall {limits.get('wall_s')}s, turns {limits.get('max_turns')}){notice}")
        elif kind == "end":
            detail = f": {ev['detail']}" if ev.get("detail") else ""
            lines.append(f"== end at {ev.get('t_s')}s: {ev.get('stop')}{detail}")
    return "\n".join(lines) + "\n"
