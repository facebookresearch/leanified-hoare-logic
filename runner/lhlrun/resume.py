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

"""Resuming a finished attempt (``python -m lhlrun extend``).

An attempt run with ``--trajectories`` also stores its *resume state*: the
conversation in the wire's own shape (reasoning items included, encrypted
content and all, so a provider can replay them), the system prompt and the
final ``Task.lean``. Resuming from it is exact: the model continues the very
conversation it had.

Attempts recorded before resume states existed can still be resumed from
their trajectory (``lossy``): the history is rebuilt from the recorded text,
tool calls and tool results; the model's reasoning items, never stored in a
trajectory, are missing.

`Resume` carries what the harness needs to continue (`harness._loop`):
history, ``Task.lean``, the counters to continue from, the parent's events
(the extended trajectory is the whole conversation) and the optional notice
appended as a user message before the first new turn.
"""

from __future__ import annotations

import copy
import gzip
import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Final, Literal

from lhlrun import tasks

SCHEMA: Final = "lhl-resume/1"
NOT_RUN: Final = "not run: the attempt had ended"

Mode = Literal["exact", "lossy"]


@dataclass
class Resume:
    mode: Mode
    system: str
    history: list[dict[str, Any]]
    task_file: str
    #: The parent's counters: the extension continues them.
    checks: int = 0
    turns: int = 0
    lean_s: float = 0.0
    wall_s: float = 0.0
    model_s: float = 0.0
    overload_wait_s: float = 0.0
    http_retries: int = 0
    tokens: dict[str, int | None] = field(default_factory=dict)
    #: The parent's trajectory events (``prompt`` ... ``end``).
    events: list[dict[str, Any]] = field(default_factory=list)
    #: Appended as a user message before the first new turn (``None``: none).
    notice: str | None = None
    #: The parent attempt: its condition, sample and attempt number.
    parent: dict[str, Any] = field(default_factory=dict)

    @property
    def active_s(self) -> float:
        """The parent's wall time that counted against its wall limit."""
        return max(self.wall_s - self.overload_wait_s, 0.0)


def state(wire: str, system: str, history: list[dict[str, Any]], task_file: str) -> dict[str, Any]:
    """The resume state an attempt stores (exact resume)."""
    return {"schema": SCHEMA, "wire": wire, "system": system,
            "history": copy.deepcopy(history), "task_file": task_file}  # fmt: skip


def state_path(trajectory_path: str) -> str:
    """``trajectories/…`` -> ``resume/…``: the resume state beside a trajectory."""
    head, _, rest = trajectory_path.partition("/")
    assert head == "trajectories", trajectory_path
    return f"resume/{rest}"


def load(path: Path) -> dict[str, Any]:
    data: dict[str, Any] = json.loads(gzip.decompress(path.read_bytes()).decode("utf-8"))
    return data


# ------------------------------------------------------------ history repair


def close_open_calls(wire: str, history: list[dict[str, Any]]) -> None:
    """Answer the tool calls of the last reply that have no result (an
    attempt that stopped on ``max_output_tokens`` with calls pending): a
    provider refuses a history with unanswered calls."""
    if wire == "responses":
        answered = {i.get("call_id") for i in history if i.get("type") == "function_call_output"}
        for item in list(history):
            if item.get("type") == "function_call" and item.get("call_id") not in answered:
                history.append({"type": "function_call_output", "call_id": item.get("call_id"),
                                "output": NOT_RUN})  # fmt: skip
        return
    if history and history[-1].get("role") == "assistant":
        uses = [b for b in history[-1].get("content") or [] if isinstance(b, dict) and b.get("type") == "tool_use"]
        if uses:
            history.append({"role": "user", "content": [
                {"type": "tool_result", "tool_use_id": b.get("id"), "content": NOT_RUN} for b in uses]})  # fmt: skip


def add_user_text(wire: str, history: list[dict[str, Any]], text: str) -> None:
    """Append a user message (merged into a pending tool-result message on
    ``/v1/messages``, where two user messages in a row are refused)."""
    if wire == "responses":
        history.append({"role": "user", "content": [{"type": "input_text", "text": text}]})
        return
    if history and history[-1].get("role") == "user":
        history[-1]["content"] = list(history[-1].get("content") or []) + [{"type": "text", "text": text}]
    else:
        history.append({"role": "user", "content": [{"type": "text", "text": text}]})


# ------------------------------------------------------- lossy reconstruction


def history_from_events(wire: str, events: list[dict[str, Any]]) -> tuple[str, list[dict[str, Any]]]:
    """The system prompt and a wire-shaped history rebuilt from trajectory
    events: text, tool calls and tool results; no reasoning items."""
    system = ""
    history: list[dict[str, Any]] = []
    for ev in events:
        kind = ev.get("kind")
        if kind == "prompt":
            system = ev.get("system", "")
            if wire == "responses":
                history.append({"role": "user", "content": [{"type": "input_text", "text": ev.get("user", "")}]})
            else:
                history.append({"role": "user", "content": [{"type": "text", "text": ev.get("user", "")}]})
        elif kind == "reply":
            calls = ev.get("calls") or []
            if wire == "responses":
                if ev.get("text"):
                    history.append({"type": "message", "role": "assistant",
                                    "content": [{"type": "output_text", "text": ev["text"]}]})  # fmt: skip
                for c in calls:
                    history.append({"type": "function_call", "call_id": c.get("id"), "name": c.get("name"),
                                    "arguments": c.get("arguments", "")})  # fmt: skip
            else:
                blocks: list[dict[str, Any]] = []
                if ev.get("text"):
                    blocks.append({"type": "text", "text": ev["text"]})
                for c in calls:
                    try:
                        args = json.loads(c.get("arguments") or "{}")
                    except ValueError:
                        args = {}
                    blocks.append({"type": "tool_use", "id": c.get("id"), "name": c.get("name"),
                                   "input": args if isinstance(args, dict) else {}})  # fmt: skip
                if not blocks:
                    blocks.append({"type": "text", "text": "(no text)"})
                history.append({"role": "assistant", "content": blocks})
        elif kind == "tool":
            if wire == "responses":
                history.append({"type": "function_call_output", "call_id": ev.get("id"),
                                "output": ev.get("output", "")})  # fmt: skip
            else:
                result = {"type": "tool_result", "tool_use_id": ev.get("id"), "content": ev.get("output", "")}
                if history and history[-1].get("role") == "user" and any(
                    isinstance(b, dict) and b.get("type") == "tool_result" for b in history[-1]["content"]
                ):
                    history[-1]["content"].append(result)
                else:
                    history.append({"role": "user", "content": [result]})
    return system, history


def task_file_from_events(template: str, events: list[dict[str, Any]], final_text: str | None) -> str:
    """``Task.lean`` at the end of the attempt: the template with the
    successful ``write``/``edit`` calls on it replayed; when that does not
    give the recorded final region, the template with that region spliced in."""
    text = template
    calls: dict[str, dict[str, Any]] = {}
    for ev in events:
        if ev.get("kind") == "reply":
            for c in ev.get("calls") or []:
                calls[c.get("id")] = c
        elif ev.get("kind") == "tool" and ev.get("name") in ("write", "edit"):
            if str(ev.get("output", "")).startswith("error"):
                continue
            call = calls.get(ev.get("id"))
            try:
                args = json.loads(call["arguments"]) if call else {}
            except ValueError:
                continue
            if not str(args.get("path", "")).endswith("Task.lean"):
                continue
            if ev["name"] == "write" and isinstance(args.get("content"), str):
                text = args["content"]
            elif isinstance(args.get("old_text"), str) and isinstance(args.get("new_text"), str):
                text = text.replace(args["old_text"], args["new_text"], 1)
    if final_text is None:
        return text
    try:
        if tasks.extract_region(text) == final_text:
            return text
    except tasks.SpliceError:
        pass
    try:
        return tasks.splice(template, final_text)
    except tasks.SpliceError:
        return text
