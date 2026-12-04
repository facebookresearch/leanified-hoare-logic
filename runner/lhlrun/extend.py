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

"""Extending finished attempts: more checks, time or turns, without rerunning.

``python -m lhlrun extend RUN_DIR --from refine@40 --k 80 [--wall-s S]
[--max-turns N] [--include-submitted]`` reads the last attempt of every
sample of condition ``--from`` and writes, in the same run directory, one
record per sample under the extended condition (``refine@40+40``, with
``,wall=S``, ``,turns=N``, ``,resubmit`` appended when given):

- an attempt that stopped on a limit (``checker_budget``, ``timeout``,
  ``max_turns``), did not pass and has checks left under the new budget is
  *resumed*: its conversation continues
  with its ``Task.lean`` and its counters, under the extended limits. A raised
  check budget is announced to the model in a user message (the prompt
  announced the old one); more time or turns are not (they never were);
- with ``--include-submitted``, attempts that ended on their own without a
  pass (``submitted``, ``gave_up``) are resumed too, with a notice;
- every other sample is *carried*: the parent's record is copied under the
  new condition (``carried: true``), so the new condition's summary covers
  every sample;
- ``error`` samples are skipped.

Resume is ``exact`` from the stored resume state, else ``lossy`` from the
trajectory (no reasoning items); an attempt with neither is skipped and
reported. Every record names its parent (``extends``). Rerunning the command
skips samples already extended.
"""

from __future__ import annotations

import dataclasses
import sys
import time
from collections.abc import Callable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any, TextIO

from lhlrun import records, resume, tasks, trajectory
from lhlrun.records import AttemptRecord

RunAttempt = Callable[..., AttemptRecord]

LIMIT_STOPS = ("checker_budget", "timeout", "max_turns")
OWN_STOPS = ("submitted", "gave_up")


class ExtendError(ValueError):
    """An extension that cannot start."""


@dataclass
class ExtendOptions:
    source: str
    k: int | None = None
    wall_s: float | None = None
    max_turns: int | None = None
    include_submitted: bool = False
    arms: Sequence[str] = ()
    tasks: Sequence[str] = ()
    parallel: int = 6
    retries: int = 2


def _parse(condition: str) -> tuple[list[int], dict[str, str]]:
    """``refine@40+40,wall=1800,resubmit`` -> ([40, 40], {"wall": "1800", "resubmit": ""})."""
    if not condition.startswith("refine@"):
        raise ExtendError(f"only refine@k conditions extend, not {condition!r}")
    head, *mods = condition[len("refine@"):].split(",")
    parts = [int(p) for p in head.split("+")]
    return parts, dict((m.split("=", 1) + [""])[:2] for m in mods)  # type: ignore[misc]


def _base_k(condition: str) -> int:
    return sum(_parse(condition)[0])


def condition_of(opts: ExtendOptions) -> str:
    parts, mods = _parse(opts.source)
    k0 = sum(parts)
    if opts.k is not None:
        if opts.k <= k0:
            raise ExtendError(f"--k {opts.k} does not raise the budget {k0}")
        parts.append(opts.k - k0)
    if opts.wall_s is not None:
        mods["wall"] = f"{opts.wall_s:g}"
    if opts.max_turns is not None:
        mods["turns"] = str(opts.max_turns)
    if opts.include_submitted:
        mods["resubmit"] = ""
    order = [m for m in ("wall", "turns", "resubmit") if m in mods] + [m for m in mods if m not in ("wall", "turns", "resubmit")]
    name = "refine@" + "+".join(str(p) for p in parts) + "".join(f",{m}={mods[m]}" if mods[m] else f",{m}" for m in order)
    if name == opts.source:
        raise ExtendError("nothing to extend: give --k, --wall-s or --max-turns")
    return name


def limits_of(opts: ExtendOptions, limits_default: Any) -> Any:
    """The extended attempts' limits: what the options raise, else what the
    source condition named (``wall=``, ``turns=``), else the defaults.  The
    condition's name and the limits enforced must agree: a source run at
    ``turns=2000`` resumes at 2000 turns, not at the default."""
    _, mods = _parse(opts.source)
    wall_s = opts.wall_s if opts.wall_s is not None else (
        float(mods["wall"]) if "wall" in mods else limits_default.wall_s)
    max_turns = opts.max_turns if opts.max_turns is not None else (
        int(mods["turns"]) if "turns" in mods else limits_default.max_turns)
    k = opts.k if opts.k is not None else _base_k(opts.source)
    return dataclasses.replace(limits_default, k=k, wall_s=wall_s, max_turns=max_turns)


def _notice(opts: ExtendOptions, parent: dict[str, Any]) -> str | None:
    parts = []
    if parent["stop"] in OWN_STOPS:
        parts.append("Task.lean does not pass yet; the attempt continues.")
    if opts.k is not None:
        left = opts.k - int(parent.get("checker_calls") or 0)
        parts.append(f"Your check budget is raised to {opts.k} checks ({left} left).")
    return " ".join(parts) or None


def to_resume(run_dir: Path, parent: dict[str, Any], template: str, opts: ExtendOptions) -> resume.Resume | None:
    """The parent's resume: exact from its resume state, else lossy from its
    trajectory; ``None`` when it has neither."""
    traj_rel = parent.get("trajectory")
    if not traj_rel:
        return None
    traj = trajectory.load(run_dir / traj_rel)
    state_file = run_dir / resume.state_path(traj_rel)
    final_text = None
    if parent.get("final_sha256"):
        f = run_dir / "final" / f"{parent['final_sha256']}.lean"
        final_text = f.read_text(encoding="utf-8") if f.exists() else None
    wire = parent.get("wire") or traj.get("wire") or "responses"
    if state_file.exists():
        st = resume.load(state_file)
        mode: resume.Mode = "exact"
        system, history, task_file = st["system"], st["history"], st["task_file"]
    else:
        mode = "lossy"
        system, history = resume.history_from_events(wire, traj["events"])
        task_file = resume.task_file_from_events(template, traj["events"], final_text)
    return resume.Resume(
        mode=mode, system=system, history=history, task_file=task_file,
        checks=int(parent.get("checker_calls") or 0), turns=int(parent.get("turns") or 0),
        lean_s=float(parent.get("lean_s") or 0.0), wall_s=float(parent.get("wall_s") or 0.0),
        model_s=float(parent.get("model_s") or 0.0), overload_wait_s=float(parent.get("overload_wait_s") or 0.0),
        http_retries=int(parent.get("http_retries") or 0), tokens=dict(parent.get("tokens") or {}),
        events=list(traj["events"]), notice=_notice(opts, parent),
        parent={"condition": parent["condition"], "sample": parent["sample"], "attempt": parent["attempt"],
                "prompt": (parent.get("provenance") or {}).get("prompt")},
    )  # fmt: skip


def _carry(parent: dict[str, Any], condition: str) -> AttemptRecord:
    rec = AttemptRecord.from_json(parent)
    rec.condition, rec.attempt, rec.retries = condition, 1, []
    rec.carried = True
    rec.extends = {"condition": parent["condition"], "sample": parent["sample"], "attempt": parent["attempt"]}
    # The same conversation: a later extension resumes it from here.
    rec.trajectory = parent.get("trajectory")
    return rec


def run_extend(
    root: Path,
    run_dir: Path,
    opts: ExtendOptions,
    run_attempt: RunAttempt,
    grader: Any,
    limits_default: Any,
    out: TextIO | None = None,
) -> str:
    """Extend ``run_dir``'s ``opts.source`` attempts; returns the new condition."""
    out = sys.stderr if out is None else out
    condition = condition_of(opts)
    recs = records.read(run_dir)
    parents = [r for r in records.latest(recs) if r.get("condition") == opts.source]
    if opts.arms:
        parents = [r for r in parents if r["arm"] in opts.arms]
    if opts.tasks:
        parents = [r for r in parents if r["task"] in opts.tasks]
    if not parents:
        raise ExtendError(f"no attempt of condition {opts.source!r} in {run_dir}")
    done = {records.sample_key(r) for r in records.latest(recs)
            if r.get("condition") == condition and r.get("verdict") != "error"}  # fmt: skip
    limits = limits_of(opts, limits_default)
    todo: list[dict[str, Any]] = []
    carried = skipped = 0
    missing: list[str] = []
    for p in parents:
        key = (p["family"], p["arm"], p["task"], p.get("model"), condition, p["sample"])
        if key in done or p["verdict"] == "error":
            skipped += p["verdict"] == "error"
            continue
        resumable = (
            p["verdict"] != "pass"
            and (p["stop"] in LIMIT_STOPS or (opts.include_submitted and p["stop"] in OWN_STOPS))
            # nothing to gain without a check left (the file is graded as it stands)
            and int(p.get("checker_calls") or 0) < limits.k
        )
        if not resumable:
            records.write(run_dir, _carry(p, condition))
            carried += 1
        elif not p.get("trajectory"):
            missing.append(f"{p['arm']}/{p['task']}")
            records.write(run_dir, _carry(p, condition))
            carried += 1
        else:
            todo.append(p)
    print(f"extend {run_dir.name} {opts.source} -> {condition}: {len(todo)} to resume, {carried} carried, "
          f"{skipped} error samples skipped" + (f"; no trajectory, carried: {', '.join(missing)}" if missing else ""),
          file=out, flush=True)  # fmt: skip
    t0 = time.monotonic()
    counter = {"n": 0}

    def job(p: dict[str, Any]) -> None:
        task = tasks.load_task(root, f"{p['family']}/{p['arm']}/{p['task']}")
        attempt = 1
        while True:
            res = to_resume(run_dir, p, task.template_text(), opts)
            assert res is not None
            try:
                rec = run_attempt(task=task, arm=p["arm"], grader=grader, model=p.get("model", ""),
                                  wire=p.get("wire"), sample=p["sample"], attempt=attempt,
                                  run_id=p["run_id"], condition=condition, limits=limits,
                                  trajectory=True, resume=res)  # fmt: skip
            except Exception as exc:  # recorded as an error, like the sweep
                rec = AttemptRecord(run_id=p["run_id"], task=p["task"], family=p["family"], arm=p["arm"],
                                    sample=p["sample"], attempt=attempt, model=p.get("model", ""),
                                    wire=p.get("wire"), condition=condition, verdict="error",
                                    reason=f"harness: {type(exc).__name__}: {exc}"[:300], stop="harness_error",
                                    extends=res.parent, resume=res.mode)  # fmt: skip
            records.write(run_dir, rec)
            if rec.verdict != "error" or attempt > opts.retries:
                break
            attempt += 1
        counter["n"] += 1
        print(f"[{counter['n']}/{len(todo)}] {time.monotonic() - t0:.0f}s {p['arm']}/{p['task']} "
              f"{p['verdict']}/{p['stop']} -> {rec.verdict} ({rec.checker_calls} checks, {res.mode})",
              file=out, flush=True)  # fmt: skip

    with ThreadPoolExecutor(max_workers=max(1, opts.parallel)) as pool:
        for f in [pool.submit(job, p) for p in todo]:
            f.result()
    return condition
