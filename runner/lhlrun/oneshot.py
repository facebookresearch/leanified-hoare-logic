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

"""The ``api`` mode: one request, one answer, one grade.

The prompt is the arm's (``prompts.build(..., "oneshot")``) with the task; the
model is offered no tools. The region is taken from the answer
(``extract_answer``) and graded once with ``grader.final``. Checker calls are
0 by construction and the condition is ``one-shot``, whatever budget the
runner names. Reached through ``harness.run_attempt(adapter="api", ...)``.
"""

from __future__ import annotations

import dataclasses
import re
import time
from pathlib import Path

from lhlrun import prompts, records, tasks
from lhlrun.grade_stub import GraderLike
from lhlrun.harness import Context, Limits, finish
from lhlrun.models import ModelClient, ModelConfig, ModelError
from lhlrun.trajectory import Recorder, reasoning_of

ADAPTER = "api"
CONDITION = "one-shot"

#: A fenced code block: opening fence with an optional info string, body,
#: closing fence on its own line.
_FENCE = re.compile(
    r"^[ \t]*```[ \t]*(?P<info>[^\n`]*)\n(?P<body>.*?)^[ \t]*```[ \t]*$",
    re.MULTILINE | re.DOTALL,
)


def extract_answer(answer: str) -> str | None:
    """The submission an answer makes, or None if it has no code block.

    The last fenced block tagged ``lean`` (or ``lean4``) is taken, else the
    last fenced block of any kind. If it carries both markers, the text
    between them is the region; if it carries neither, the whole block is.
    A block with broken markers is returned as is: the grader refuses it
    (``fail/splice``), and it is stored like any final submission.
    """
    blocks = [
        (match.group("info").strip().split(" ")[0].lower(), match.group("body"))
        for match in _FENCE.finditer(answer)
    ]
    if not blocks:
        return None
    tagged = [body for info, body in blocks if info in ("lean", "lean4")]
    body = tagged[-1] if tagged else blocks[-1][1]
    try:
        return tasks.extract_region(body)
    except tasks.SpliceError:
        return body


def run_oneshot(
    *,
    task: tasks.Task,
    arm: str,
    grader: GraderLike,
    ctx: Context,
    cfg: ModelConfig,
    limits: Limits,
    client: ModelClient | None,
    run_id: str,
    sample: int,
    attempt: int,
    arms_dir: Path | None,
    trajectory: bool = False,
) -> records.AttemptRecord:
    """Run one ``api`` attempt. Only ``limits.wall_s`` applies (to the request)."""
    started = time.monotonic()
    template = task.template_text()
    files = prompts.task_sources(ctx.root, template)
    prompt = prompts.build(template, files, arm, "oneshot", 0, arms_dir)
    client = client or ModelClient(cfg)
    conversation = client.start(prompt.system, prompt.user)
    rec = Recorder(wire=cfg.wire, model=cfg.model, system=prompt.system, user=prompt.user) if trajectory else None
    submission: str | None = None
    turns = 0
    try:
        reply = client.send(conversation, (), started + limits.wall_s)
    except ModelError as error:
        stop, detail = error.kind, error.detail
    else:
        turns = 1
        stop, detail = reply.stop or "submitted", reply.stop_detail
        submission = extract_answer(reply.text)
        if rec is not None:
            rec.reply(
                1,
                text=reply.text,
                calls=reply.calls,
                usage=reply.usage.as_record(),
                reasoning=reasoning_of(conversation.history[1:]),
                stop=reply.stop,
                served_model=reply.served_model,
            )
    record = finish(
        task=task,
        arm=arm,
        model=cfg.model,
        wire=cfg.wire,
        cfg=cfg,
        ctx=ctx,
        prompt_version=prompt.version,
        grader=grader,
        final_text=submission,
        stop=stop,
        client=client,
        started=started,
        adapter=ADAPTER,
        condition=CONDITION,
        run_id=run_id,
        sample=sample,
        attempt=attempt,
        checker_calls=0,
        checker_budget=0,
        lean_s=0.0,
        limits=dataclasses.replace(limits, k=0, max_turns=1, bash=False),
        turns=turns,
        no_text_reason="no_answer",
        error_detail=detail,
    )
    if rec is not None:
        rec.end(record.stop, detail)
        record.trajectory_data = rec.to_json()
    return record
