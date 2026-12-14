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

"""``lhl-harness``: the agent loop over ``read``/``write``/``edit``/``bash``/``check``.

``run_attempt(task=..., arm=..., model=..., grader=..., ...)`` runs one attempt
and returns a ``records.AttemptRecord`` (``docs/PROTOCOL.md`` §5-6, §10). The
``adapter`` selects the mode: ``lhl-harness`` (this loop), ``api`` (one-shot,
``lhlrun.oneshot``) or ``mock`` (no model: a canned answer, for regression).

The loop:

1. a private workspace gets ``Task.lean`` (the template), copies of the
   library sources the template imports (``prompts.task_sources``) and the
   arm's worked examples (``prompts.arm_examples``, ``example_sources``);
2. the model is prompted (``prompts.build``) and called in a loop. Each reply's
   tool calls run in order and their results go back; a reply with no tool
   call ends the attempt (``submitted``);
3. ``check`` sends the region of ``Task.lean`` to ``grader.check`` and returns
   ``CheckResult.feedback()``: the ``lhl-check`` result and the Lean messages
   (decision 5, shaped by ``lhlrun.feedback``), with a warning when the file
   differs from the template outside the markers (also put in front of the
   final diagnostics; never in the verdict). Offered only when ``k > 0``; counted; the call after the
   ``k``-th ends the attempt (``checker_budget``). A file whose markers are
   broken is refused without running Lean and without counting;
4. ``bash`` runs under ``sandbox.bash_profile``: no network, the workspace
   writable, no toolchain, no library (decision 7). ``check`` is thus the only
   way to run Lean, and the count is exact by construction;
5. the attempt stops at the wall limit (``timeout``), the turn limit
   (``max_turns``), or on what the API reports (``context_length``,
   ``max_output_tokens``, ``refusal``, ``rate_limit``, ``http_error``);
6. ``Task.lean`` as left is graded once with ``grader.final``, except after
   ``rate_limit`` and ``http_error``: those are ``error`` verdicts, retried by
   the runner and never counted as ``fail``.

Nothing of the conversation is kept: the record holds counts, times, the
verdict and a diagnostic excerpt; ``final_text`` (the final region) is stored
by hash by ``records.write``.
"""

from __future__ import annotations

import dataclasses
import functools
import os
import shutil
import subprocess
import tempfile
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from lhlrun import PROTOCOL_VERSION, feedback, prompts, records, tasks
from lhlrun import resume as resume_mod
from lhlrun.trajectory import Recorder, reasoning_of
from lhlrun.config import RUNNER_DIR, Config
from lhlrun.grade import CheckResult
from lhlrun.grade_stub import GraderLike
from lhlrun.models import (
    ENV_MODEL,
    ENV_WIRE,
    Conversation,
    ModelClient,
    ModelConfig,
    ModelError,
    Reply,
    ToolCall,
    ToolSpec,
)
from lhlrun.sandbox import Sandbox, bash_profile

ADAPTER = "lhl-harness"
ADAPTERS = ("lhl-harness", "api", "mock")
TASK_FILE = "Task.lean"

#: ``LHL_MOCK_DIR/<family>/<arm>/<bench>.lean`` is the ``mock`` adapter's answer.
ENV_MOCK_DIR = "LHL_MOCK_DIR"


@dataclass(frozen=True)
class Limits:
    """The limits that define a condition (decision 9)."""

    wall_s: float = 900.0
    #: Enforced by the grader (``LHL_CHECK_TIMEOUT_S``); stated here for reference.
    check_s: float = 120.0
    max_turns: int = 120
    #: Checker budget; 0 means no ``check`` tool.
    k: int = 25
    #: Default and maximum seconds per ``bash`` call.
    bash_s: float = 120.0
    #: Memory cap of a ``bash`` call, in MiB.
    memory_mb: int = 3072
    #: Cap on one tool result returned to the model.
    tool_output_bytes: int = 50_000
    #: Offer ``bash``. On in sweeps (decision 7); tests may turn it off.
    bash: bool = True

    @property
    def condition(self) -> str:
        return f"refine@{self.k}"


@dataclass(frozen=True)
class Context:
    """What the record needs beyond the attempt itself."""

    root: Path
    toolchain: str
    library_sha: str
    sandbox: Sandbox | None
    #: The grader's own limits (Lean and comparator timeouts, memory), if known.
    grader_limits: dict[str, Any] = dataclasses.field(default_factory=dict)


def clip_bytes(text: str, limit: int, keep: str = "head") -> str:
    """At most ``limit`` UTF-8 bytes of ``text``, cut on a character boundary."""
    data = text.encode("utf-8")
    if len(data) <= limit:
        return text
    if keep == "head":
        return data[:limit].decode("utf-8", "ignore")
    return data[-limit:].decode("utf-8", "ignore")


def clip_output(text: str, limit: int, keep: str = "head") -> str:
    """``clip_bytes`` with a note saying what was cut, for tool results."""
    size = len(text.encode("utf-8"))
    if size <= limit:
        return text
    which = "first" if keep == "head" else "last"
    note = f"[output truncated: {size} bytes, showing the {which} {limit}]"
    kept = clip_bytes(text, limit, keep)
    return f"{kept}\n{note}" if keep == "head" else f"{note}\n{kept}"


@functools.cache
def harness_sha() -> str:
    """The runner's commit, ``-dirty`` when ``runner/`` has local changes."""
    try:
        head = subprocess.run(
            ["git", "-C", str(RUNNER_DIR), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
        dirty = subprocess.run(
            ["git", "-C", str(RUNNER_DIR), "status", "--porcelain", "--", "."],
            capture_output=True,
            text=True,
            check=True,
        ).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return ""
    return f"{head}-dirty" if dirty else head


def context_of(grader: GraderLike, root: Path | None, sandbox: Sandbox | None) -> Context:
    """Root, toolchain, library sha and sandbox, from a real ``Grader`` if given."""
    cfg = getattr(grader, "cfg", None)
    if not isinstance(cfg, Config):
        cfg = None
    base = root or (cfg.root if cfg is not None else RUNNER_DIR.parent)
    if sandbox is None:
        found = getattr(grader, "sandbox", None)
        sandbox = found if isinstance(found, Sandbox) else None
    try:
        toolchain = (base / "lean-toolchain").read_text(encoding="utf-8").strip()
    except OSError:
        toolchain = ""
    library_sha = cfg.library_sha if cfg is not None else ""
    grader_limits: dict[str, Any] = {}
    if cfg is not None:
        grader_limits = {
            "memory_mb": cfg.memory_mb,
            "check_timeout_s": cfg.check_timeout_s,
            "comparator_timeout_s": cfg.comparator_timeout_s,
        }
    return Context(base, toolchain, library_sha, sandbox, grader_limits)


# ---------------------------------------------------------------- tools


class ToolError(Exception):
    """A tool call that cannot run; its message goes back to the model."""


def resolve(workspace: Path, path: str) -> Path:
    """A workspace-relative path, refusing anything that leaves the workspace."""
    if not path:
        raise ToolError("empty path")
    relative = Path(path)
    if relative.is_absolute() or ".." in relative.parts:
        raise ToolError(f"path outside the working directory: {path}")
    root = workspace.resolve()
    target = (root / relative).resolve()
    if not target.is_relative_to(root):
        raise ToolError(f"path outside the working directory: {path}")
    return target


def tool_read(workspace: Path, path: str, offset: int | None, limit: int | None, cap: int) -> str:
    try:
        lines = resolve(workspace, path).read_text(encoding="utf-8").splitlines()
    except FileNotFoundError as error:
        raise ToolError(f"no such file: {path}") from error
    except (OSError, UnicodeError) as error:
        raise ToolError(str(error)) from error
    start = max((offset or 1) - 1, 0)
    stop = None if limit is None else start + max(limit, 0)
    return clip_output("\n".join(lines[start:stop]), cap)


def tool_write(workspace: Path, path: str, content: str) -> str:
    target = resolve(workspace, path)
    try:
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
    except OSError as error:
        raise ToolError(str(error)) from error
    return f"wrote {len(content.encode('utf-8'))} bytes to {path}"


def tool_edit(workspace: Path, path: str, old: str, new: str) -> str:
    target = resolve(workspace, path)
    try:
        text = target.read_text(encoding="utf-8")
    except FileNotFoundError as error:
        raise ToolError(f"no such file: {path}") from error
    except (OSError, UnicodeError) as error:
        raise ToolError(str(error)) from error
    if not old:
        raise ToolError("old_text is empty")
    count = text.count(old)
    if count != 1:
        raise ToolError(f"old_text must occur exactly once in {path}; it occurs {count} times")
    try:
        target.write_text(text.replace(old, new, 1), encoding="utf-8")
    except OSError as error:
        raise ToolError(str(error)) from error
    return f"edited {path}"


def tool_bash(
    sandbox: Sandbox, workspace: Path, command: str, timeout_s: float, limits: Limits
) -> str:
    """Run ``command`` under the bash profile; its output (tail) and status."""
    profile = bash_profile(workspace.resolve())
    result = sandbox.run(profile, ["/bin/bash", "-c", command], timeout_s, limits.memory_mb)
    output = result.stdout.rstrip("\n")
    if result.stderr:
        output += "\n" + result.stderr.rstrip("\n")
    if result.timed_out:
        status = f"killed after {timeout_s:.0f} s (timeout)"
    else:
        status = f"exit status {result.returncode}"
    return f"{clip_output(output, limits.tool_output_bytes, keep='tail')}\n[{status}]"


def _schema(properties: dict[str, Any], required: Sequence[str]) -> dict[str, Any]:
    return {
        "type": "object",
        "properties": properties,
        "required": list(required),
        "additionalProperties": False,
    }


READ = ToolSpec(
    "read",
    "Read a file of the working directory, optionally a range of lines.",
    _schema(
        {
            "path": {"type": "string", "description": "Relative to the working directory."},
            "offset": {"type": "integer", "description": "First line, 1-based (default 1)."},
            "limit": {"type": "integer", "description": "Number of lines (default: all)."},
        },
        ["path"],
    ),
)
WRITE = ToolSpec(
    "write",
    "Create or overwrite a file of the working directory.",
    _schema({"path": {"type": "string"}, "content": {"type": "string"}}, ["path", "content"]),
)
EDIT = ToolSpec(
    "edit",
    "Replace the only occurrence of old_text by new_text in a file.",
    _schema(
        {
            "path": {"type": "string"},
            "old_text": {"type": "string", "description": "Exact text; must occur once."},
            "new_text": {"type": "string"},
        },
        ["path", "old_text", "new_text"],
    ),
)
CHECK = ToolSpec(
    "check",
    "Elaborate Task.lean and grade it: verdict, checks, Lean messages. Counted.",
    _schema({}, []),
)


def bash_spec(limits: Limits) -> ToolSpec:
    return ToolSpec(
        "bash",
        "Run a shell command in the working directory: sandboxed, no network, "
        f"no Lean. Default and maximum timeout {limits.bash_s:.0f} s.",
        _schema(
            {
                "command": {"type": "string"},
                "timeout": {"type": "integer", "description": "Seconds."},
            },
            ["command"],
        ),
    )


def tools_for(limits: Limits) -> list[ToolSpec]:
    """The tools offered: ``check`` only when ``k > 0``, ``bash`` when enabled."""
    tools = [READ, WRITE, EDIT]
    if limits.bash:
        tools.append(bash_spec(limits))
    if limits.k > 0:
        tools.append(CHECK)
    return tools


def _str_arg(arguments: Mapping[str, Any], name: str) -> str:
    value = arguments.get(name)
    if not isinstance(value, str):
        raise ToolError(f"argument {name!r} must be a string")
    return value


def _int_arg(arguments: Mapping[str, Any], name: str) -> int | None:
    value = arguments.get(name)
    if value is None:
        return None
    if not isinstance(value, int) or isinstance(value, bool):
        raise ToolError(f"argument {name!r} must be an integer")
    return value


# ---------------------------------------------------------------- the loop


@dataclass
class _State:
    """Mutable per-attempt counters."""

    checks: int = 0
    lean_s: float = 0.0
    turns: int = 0
    stop: str | None = None
    #: Why the attempt ended on an error (kept as the diagnostic excerpt).
    detail: str = ""


@dataclass(frozen=True)
class _Env:
    """What a tool call needs."""

    workspace: Path
    task: tasks.Task
    limits: Limits
    grader: GraderLike
    sandbox: Sandbox | None
    deadline: float


def _check(env: _Env, state: _State) -> str:
    if state.checks >= env.limits.k:
        state.stop = "checker_budget"
        return f"check refused: the budget of {env.limits.k} checks is spent"
    text = resolve(env.workspace, TASK_FILE).read_text(encoding="utf-8")
    try:
        region = tasks.extract_region(text)
    except tasks.SpliceError as error:
        return f"check not run (not counted): {error}"
    state.checks += 1
    result: CheckResult = env.grader.check(env.task, region)
    state.lean_s += result.lean_s
    note = feedback.outside_marker_note(env.task.template_text(), text)
    # characters, not bytes: leave room for multi-byte symbols (σ, ⊢, ∧)
    budget = env.limits.tool_output_bytes * 4 // 5
    text_out = result.feedback(budget, [note] if note else [])
    return clip_output(text_out, env.limits.tool_output_bytes)


def _dispatch(call: ToolCall, env: _Env, state: _State) -> str:
    """Run one tool call; tool errors become the result text."""
    args = call.arguments
    if args is None:
        return f"error: arguments are not a JSON object: {call.raw[:200]}"
    limits = env.limits
    try:
        if call.name == "read":
            return tool_read(
                env.workspace,
                _str_arg(args, "path"),
                _int_arg(args, "offset"),
                _int_arg(args, "limit"),
                limits.tool_output_bytes,
            )
        if call.name == "write":
            return tool_write(env.workspace, _str_arg(args, "path"), _str_arg(args, "content"))
        if call.name == "edit":
            return tool_edit(
                env.workspace,
                _str_arg(args, "path"),
                _str_arg(args, "old_text"),
                _str_arg(args, "new_text"),
            )
        if call.name == "bash" and limits.bash and env.sandbox is not None:
            asked = _int_arg(args, "timeout")
            remaining = env.deadline - time.monotonic()
            timeout = max(min(float(asked or limits.bash_s), limits.bash_s, remaining), 1.0)
            return tool_bash(env.sandbox, env.workspace, _str_arg(args, "command"), timeout, limits)
        if call.name == "check" and limits.k > 0:
            return _check(env, state)
    except ToolError as error:
        return f"error: {error}"
    except (OSError, UnicodeError) as error:
        return f"error: {error}"
    return f"error: unknown tool {call.name!r}"


def _workspace(task: tasks.Task, files: Mapping[str, str], parent: Path | None) -> Path:
    root = Path(tempfile.mkdtemp(prefix="lhl-attempt-", dir=parent))
    for relative, content in files.items():
        target = resolve(root, relative)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
    (root / TASK_FILE).write_text(task.template_text(), encoding="utf-8")
    return root


def submission_of(file_text: str) -> str:
    """What is graded from a whole file: its region, or the file if markers are broken.

    The grader refuses the latter (``fail/splice``), and ``final_sha256``
    hashes exactly this text, as ``records.write`` requires.
    """
    try:
        return tasks.extract_region(file_text)
    except tasks.SpliceError:
        return file_text


#: Stops after which nothing is graded: infrastructure, retried by the runner.
ERROR_STOPS = ("rate_limit", "http_error")


def finish(
    *,
    task: tasks.Task,
    arm: str,
    model: str,
    wire: str | None,
    cfg: ModelConfig | None,
    ctx: Context,
    prompt_version: str,
    grader: GraderLike,
    final_text: str | None,
    stop: str,
    client: ModelClient | None,
    started: float,
    adapter: str,
    condition: str,
    run_id: str,
    sample: int,
    attempt: int,
    checker_calls: int,
    checker_budget: int,
    lean_s: float,
    limits: Limits | None = None,
    turns: int = 0,
    no_text_reason: str = "no_answer",
    error_detail: str = "",
    notice: str | None = None,
) -> records.AttemptRecord:
    """Grade ``final_text`` (unless the attempt ended on an error) and record.
    ``notice`` (edits outside the markers) heads the diagnostics; it never
    changes the verdict."""
    record = records.AttemptRecord(
        run_id=run_id,
        task=task.bench,
        family=task.family,
        arm=arm,
        sample=sample,
        attempt=attempt,
        adapter=adapter,
        model=model,
        wire=wire,
        condition=condition,
        checker_calls=checker_calls,
        checker_budget=checker_budget,
        stop=stop,
        final_text=final_text,
        turns=turns,
    )
    if client is not None:
        usage = client.usage
        record.tokens = records.Tokens(
            in_=usage.input,
            out=usage.output,
            cached_in=usage.cached_input,
            reasoning=usage.reasoning,
        )
        record.model_s = round(client.model_s, 3)
        # The count only: `record.retries` is the sweep's attempt history, and
        # each retry's detail is in the log (logger `lhlrun.models`).
        record.http_retries = len(client.retries)
        record.overload_wait_s = round(getattr(client, "overload_wait_s", 0.0), 3)
    if stop in ERROR_STOPS:
        record.verdict, record.reason = "error", stop
        record.diagnostics = records.excerpt(error_detail)
    elif final_text is None:
        record.verdict, record.reason = "fail", no_text_reason
    else:
        final = grader.final(task, final_text)
        record.verdict, record.proved, record.reason = final.verdict, final.proved, final.reason
        record.checks = dict(final.checks)
        record.axioms = list(final.axioms)
        record.heartbeats = dict(final.heartbeats) if final.heartbeats is not None else None
        record.grade_s = round(final.grade_s, 3)
        record.grade_reused = final.grade_reused
        record.final_sha256 = final.final_sha256
        record.cache_key = final.cache_key or None
        diagnostics = f"{notice}\n{final.diagnostics}" if notice else final.diagnostics
        record.diagnostics = records.excerpt(diagnostics)
        lean_s += final.lean_s
    record.lean_s = round(lean_s, 3)
    record.wall_s = round(time.monotonic() - started, 3)
    record.provenance = records.Provenance(
        protocol=PROTOCOL_VERSION,
        toolchain=ctx.toolchain,
        library_sha=ctx.library_sha,
        harness_sha=harness_sha(),
        prompt=prompt_version,
        api_host=cfg.api_host if cfg is not None else None,
        temperature=cfg.temperature if cfg is not None else None,
        reasoning_effort=cfg.reasoning_effort if cfg is not None else None,
        seed=None,
        sandbox=ctx.sandbox.version() if ctx.sandbox is not None else "",
        limits=(dataclasses.asdict(limits) | ctx.grader_limits) if limits is not None else {},
    )
    return record


def model_config(
    model: str, wire: str | None, environ: Mapping[str, str] | None = None
) -> ModelConfig:
    """``ModelConfig.from_env`` with the model and wire the runner names."""
    env = dict(os.environ if environ is None else environ)
    if model:
        env[ENV_MODEL] = model
    if wire:
        env[ENV_WIRE] = wire
    return ModelConfig.from_env(env)


def run_attempt(
    *,
    task: tasks.Task,
    arm: str,
    grader: GraderLike,
    model: str = "",
    adapter: str = ADAPTER,
    wire: str | None = None,
    sample: int = 0,
    attempt: int = 1,
    run_id: str = "",
    condition: str | None = None,
    checker_budget: int | None = None,
    limits: Limits | None = None,
    model_cfg: ModelConfig | None = None,
    client: ModelClient | None = None,
    sandbox: Sandbox | None = None,
    root: Path | None = None,
    arms_dir: Path | None = None,
    workdir: Path | None = None,
    keep_workspace: bool = False,
    trajectory: bool = False,
    resume: resume_mod.Resume | None = None,
) -> records.AttemptRecord:
    """Run one attempt and return its record (written by ``records.write``).

    With ``trajectory`` the record carries the attempt's events
    (``record.trajectory_data``, ``lhlrun.trajectory``; stored by
    ``records.write``), and the state to resume it from
    (``record.resume_state``, ``lhlrun.resume``). With ``resume`` the attempt
    continues a finished one (``lhlrun extend``): its conversation, its
    ``Task.lean`` and its counters; ``limits`` are the extended ones.

    ``checker_budget`` overrides ``limits.k``. The model route comes from
    ``model_cfg`` or, by default, from the ``LHL_*`` environment with
    ``model`` and ``wire`` substituted. Raises ``prompts.PromptError`` for a
    missing arm document and ``sandbox.SandboxUnavailable`` without bwrap,
    both before any model call. A grader exception propagates: it is a bug,
    not a verdict.
    """
    if adapter not in ADAPTERS:
        raise ValueError(f"adapter must be one of {ADAPTERS}, got {adapter!r}")
    limits = limits or Limits()
    if checker_budget is not None:
        limits = dataclasses.replace(limits, k=checker_budget)
    ctx = context_of(grader, root, sandbox)
    common: dict[str, Any] = {
        "task": task,
        "arm": arm,
        "grader": grader,
        "ctx": ctx,
        "run_id": run_id,
        "sample": sample,
        "attempt": attempt,
        "arms_dir": arms_dir,
    }
    if resume is not None and adapter != ADAPTER:
        raise ValueError(f"only the {ADAPTER} adapter resumes an attempt")
    if adapter == "mock":
        return run_mock(model=model, wire=wire, condition=condition or limits.condition, **common)
    cfg = model_cfg or model_config(model, wire)
    if adapter == "api":
        from lhlrun.oneshot import run_oneshot

        return run_oneshot(cfg=cfg, limits=limits, client=client, trajectory=trajectory, **common)
    return _loop(
        cfg=cfg,
        limits=limits,
        client=client,
        condition=condition or limits.condition,
        workdir=workdir,
        keep_workspace=keep_workspace,
        trajectory=trajectory,
        resume=resume,
        **common,
    )


def _loop(
    *,
    task: tasks.Task,
    arm: str,
    grader: GraderLike,
    ctx: Context,
    cfg: ModelConfig,
    limits: Limits,
    client: ModelClient | None,
    condition: str,
    run_id: str,
    sample: int,
    attempt: int,
    arms_dir: Path | None,
    workdir: Path | None,
    keep_workspace: bool,
    trajectory: bool = False,
    resume: resume_mod.Resume | None = None,
) -> records.AttemptRecord:
    started = time.monotonic()
    deadline = started + limits.wall_s - (resume.active_s if resume is not None else 0.0)
    template = task.template_text()
    files = prompts.task_sources(ctx.root, template)
    examples = prompts.example_sources(prompts.examples_root(arms_dir), prompts.arm_examples(arm, arms_dir), files)
    prompt = prompts.build(template, files, arm, "harness", limits.k, arms_dir, limits.bash, examples)
    sandbox = ctx.sandbox
    if limits.bash:
        if sandbox is None:
            sandbox = Sandbox()
            ctx = dataclasses.replace(ctx, sandbox=sandbox)
        sandbox.version()  # SandboxUnavailable before any model call
    client = client or ModelClient(cfg)
    tools = tools_for(limits)
    state = _State()
    workspace = _workspace(task, {**examples, **files}, workdir)
    if resume is not None:
        state.checks, state.turns, state.lean_s = resume.checks, resume.turns, resume.lean_s
        (workspace / TASK_FILE).write_text(resume.task_file, encoding="utf-8")
    env = _Env(workspace, task, limits, grader, sandbox, deadline)

    def deadline_now() -> float:
        # Waits on an overloaded server do not count against the wall limit
        # (ModelConfig.pause_on_overload, PROTOCOL §10).
        waited = getattr(client, "overload_wait_s", 0.0) if cfg.pause_on_overload else 0.0
        return deadline + waited

    rec = Recorder(wire=cfg.wire, model=cfg.model, system=prompt.system, user=prompt.user) if trajectory else None
    try:
        if resume is None:
            conversation = client.start(prompt.system, prompt.user)
        else:
            history = list(resume.history)
            resume_mod.close_open_calls(cfg.wire, history)
            if resume.notice:
                resume_mod.add_user_text(cfg.wire, history, resume.notice)
            conversation = Conversation(resume.system, history)
            if rec is not None:
                rec.events = [e for e in resume.events if e.get("kind") != "end"]
                rec.started -= resume.active_s
                rec.events.append({"kind": "extend", "t_s": round(resume.active_s, 3), "mode": resume.mode,
                                   "notice": resume.notice, "limits": dataclasses.asdict(limits)})
        while state.stop is None:
            if time.monotonic() >= deadline_now():
                state.stop = "timeout"
                break
            if state.turns >= limits.max_turns:
                state.stop = "max_turns"
                break
            seen = len(conversation.history)
            try:
                reply: Reply = client.send(conversation, tools, deadline_now())
            except ModelError as error:
                state.stop, state.detail = error.kind, error.detail
                break
            env = dataclasses.replace(env, deadline=deadline_now())
            state.turns += 1
            if rec is not None:
                rec.reply(
                    state.turns,
                    text=reply.text,
                    calls=reply.calls,
                    usage=reply.usage.as_record(),
                    reasoning=reasoning_of(conversation.history[seen:]),
                    stop=reply.stop,
                    served_model=reply.served_model,
                )
            if reply.stop is not None:
                state.stop, state.detail = reply.stop, reply.stop_detail
                break
            if not reply.calls:
                state.stop = "submitted"
                break
            results: list[tuple[ToolCall, str]] = []
            for call in reply.calls:
                began = time.monotonic()
                if state.stop is not None:
                    output = "not run: the attempt has ended"
                else:
                    output = _dispatch(call, env, state)
                results.append((call, output))
                if rec is not None:
                    rec.tool(state.turns, call, output, time.monotonic() - began)
            client.add_results(conversation, results)
        try:
            task_file: str | None = (workspace / TASK_FILE).read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            task_file = None
        final_text = submission_of(task_file) if task_file is not None else None
        notice = feedback.outside_marker_note(template, task_file) if task_file is not None else None
        record = finish(
            task=task,
            arm=arm,
            model=cfg.model,
            wire=cfg.wire,
            cfg=cfg,
            ctx=ctx,
            prompt_version=prompt.version,
            grader=grader,
            final_text=final_text,
            stop=state.stop or "submitted",
            client=client,
            started=started,
            adapter=ADAPTER,
            condition=condition,
            run_id=run_id,
            sample=sample,
            attempt=attempt,
            checker_calls=state.checks,
            checker_budget=limits.k,
            lean_s=state.lean_s,
            limits=limits,
            turns=state.turns,
            no_text_reason="no_file",
            error_detail=state.detail,
            notice=notice,
        )
        if rec is not None:
            rec.end(record.stop, state.detail)
            record.trajectory_data = rec.to_json()
            if task_file is not None:
                record.resume_state = resume_mod.state(cfg.wire, conversation.system, conversation.history, task_file)
        if resume is not None:
            _continue_record(record, resume)
        return record
    finally:
        if not keep_workspace:
            shutil.rmtree(workspace, ignore_errors=True)


def _continue_record(record: records.AttemptRecord, resume: resume_mod.Resume) -> None:
    """An extension's record counts the parent's costs too."""
    t = resume.tokens
    record.tokens = records.Tokens(
        in_=record.tokens.in_ + int(t.get("in") or 0),
        out=record.tokens.out + int(t.get("out") or 0),
        cached_in=record.tokens.cached_in + int(t.get("cached_in") or 0),
        reasoning=None if record.tokens.reasoning is None and t.get("reasoning") is None
        else (record.tokens.reasoning or 0) + int(t.get("reasoning") or 0),
    )
    record.wall_s = round(record.wall_s + resume.wall_s, 3)
    record.model_s = round(record.model_s + resume.model_s, 3)
    record.overload_wait_s = round(record.overload_wait_s + resume.overload_wait_s, 3)
    record.http_retries += resume.http_retries
    record.resume = resume.mode
    record.extends = dict(resume.parent)
    if resume.parent.get("prompt"):
        record.provenance.prompt = f"{resume.parent['prompt']}+extend"


def run_mock(
    *,
    task: tasks.Task,
    arm: str,
    grader: GraderLike,
    ctx: Context,
    model: str,
    wire: str | None,
    condition: str,
    run_id: str,
    sample: int,
    attempt: int,
    arms_dir: Path | None,
) -> records.AttemptRecord:
    """The ``mock`` adapter: no model; ``$LHL_MOCK_DIR/<family>/<arm>/<bench>.lean``
    (a whole file or a bare region) is the answer, else the template itself."""
    started = time.monotonic()
    mock_dir = os.environ.get(ENV_MOCK_DIR)
    answer = Path(mock_dir) / task.family / task.arm / f"{task.bench}.lean" if mock_dir else None
    if answer is not None and answer.is_file():
        text = answer.read_text(encoding="utf-8")
    else:
        text = task.template_text()
    return finish(
        task=task,
        arm=arm,
        model=model or "mock",
        wire=wire,
        cfg=None,
        ctx=ctx,
        prompt_version="mock",
        grader=grader,
        final_text=submission_of(text),
        stop="submitted",
        client=None,
        started=started,
        adapter="mock",
        condition=condition,
        run_id=run_id,
        sample=sample,
        attempt=attempt,
        checker_calls=0,
        checker_budget=0,
        lean_s=0.0,
    )
