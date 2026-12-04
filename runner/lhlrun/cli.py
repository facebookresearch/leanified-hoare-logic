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

"""Command line.

    python -m lhlrun grade TASK FILE      final grade (lhl-check AND comparator), JSON on stdout
    python -m lhlrun check TASK FILE      one agent check, JSON on stdout
    python -m lhlrun tasks [--family F] [--arm A]
    python -m lhlrun run --arm A --family F --model M [--tasks a,b] [--samples N]
                         [--budget K] [--adapter lhl-harness|api|mock] [--wire W]
                         [--run-id ID] [--runs-dir DIR]
    python -m lhlrun sweep --arms A[,B] --families F[,G] --models M[,N] [--samples N]
                           [--k 0,25] [--tasks a,b] [--adapter ...] [--wire W]
                           [--parallel 8] [--lean-slots N] [--retries 2]
                           [--run-id ID] [--runs-dir DIR] [--force] [--trajectories]
                           [--wall-s S] [--max-turns N]
    python -m lhlrun summary RUN_DIR
    python -m lhlrun show (FILE.json.gz | RUN_DIR --task T [--arm A] [--sample S]
                           [--attempt N]) [--full] [--prompt]
    python -m lhlrun extend RUN_DIR --from refine@K [--k K2] [--wall-s S] [--max-turns N]
                           [--include-submitted] [--arms A,B] [--tasks a,b]
                           [--parallel 6] [--lean-slots N] [--retries 2]

TASK is `family/arm/bench` (from `tasks/manifest.jsonl`) or a template path.
`grade` exits 0 on pass, 1 on fail or cheat, 2 on error.

`sweep` (and `run`, its one-arm, one-model form) drives the agent harness
of `lhlrun.harness` through `harness.run_attempt(...)` (`lhlrun.sweep`):
bounded parallel attempts, a shared Lean-slot pool for grading, resumable
by `--run-id`, retries of `error` verdicts, a progress line on stderr.
`--trajectories` keeps each attempt's conversation (`lhlrun.trajectory`);
`show` prints one. `extend` continues finished attempts under larger limits
(`lhlrun.extend`).
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import sys
import uuid
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Any

from lhlrun import records, tasks, trajectory
from lhlrun.config import Config
from lhlrun.grade import Grader
from lhlrun.sandbox import SandboxUnavailable
from lhlrun.slots import LeanSlots
from lhlrun.sweep import SweepError, SweepOptions, run_sweep

RunAttempt = Callable[..., records.AttemptRecord]


def _harness_run_attempt() -> RunAttempt:
    """`lhlrun.harness.run_attempt`, or a stub until the harness lands."""
    try:
        from lhlrun import harness  # type: ignore[attr-defined]
    except ImportError:
        def stub(**kwargs: Any) -> records.AttemptRecord:
            raise NotImplementedError("lhlrun.harness is not installed yet (agent P3-harness)")
        return stub
    run_attempt: RunAttempt = harness.run_attempt
    return run_attempt


def _print_json(obj: object) -> None:
    json.dump(obj, sys.stdout, indent=2, ensure_ascii=False, default=str)
    sys.stdout.write("\n")


def cmd_grade(args: argparse.Namespace, cfg: Config) -> int:
    task = tasks.load_task(cfg.root, args.task)
    text = Path(args.file).read_text(encoding="utf-8")
    grader = Grader(cfg)
    if args.command == "check":
        result = grader.check(task, text)
        _print_json(result.to_json())
        verdict = result.verdict
    else:
        final = grader.final(task, text)
        _print_json(final.to_json())
        verdict = final.verdict
    return {"pass": 0, "fail": 1, "cheat": 1}.get(verdict, 2)


def cmd_tasks(args: argparse.Namespace, cfg: Config) -> int:
    for t in tasks.select(cfg.root, args.family, args.arm):
        print(f"{t.id}\t{t.arm}\t{','.join(t.offered)}")
    return 0


def _new_run_id() -> str:
    return datetime.datetime.now(datetime.UTC).strftime("%Y%m%d-%H%M%S") + "-" + uuid.uuid4().hex[:6]


def _csv(value: str | None) -> list[str]:
    return [v for v in (value or "").split(",") if v]


def cmd_sweep(args: argparse.Namespace, cfg: Config, run_attempt: RunAttempt | None = None) -> int:
    if args.command == "run":
        arms, families, models, ks = [args.arm], [args.family], [args.model], [args.budget]
    else:
        arms, families, models = _csv(args.arms), _csv(args.families), _csv(args.models)
        ks = [int(k) for k in _csv(args.k)]
    if args.adapter != "mock" and (not models or any(not m for m in models)):
        raise SweepError("no model: pass --model/--models or set LHL_MODEL")
    opts = SweepOptions(
        arms=arms, families=families, models=models, samples=args.samples, ks=ks,
        adapter=args.adapter, wire=args.wire, parallel=args.parallel, retries=args.retries,
        tasks=_csv(args.tasks), run_id=args.run_id or _new_run_id(), runs_dir=Path(args.runs_dir),
        force=args.force, trajectories=getattr(args, "trajectories", False),
        wall_s=getattr(args, "wall_s", None), max_turns=getattr(args, "max_turns", None),
    )
    grader = Grader(cfg, slots=LeanSlots(args.lean_slots))
    attempt_fn = run_attempt if run_attempt is not None else _harness_run_attempt()
    run_dir = run_sweep(cfg, grader, opts, attempt_fn)
    _print_json(records.summarize(run_dir))
    return 0


def cmd_summary(args: argparse.Namespace, cfg: Config) -> int:
    _print_json(records.summarize(Path(args.run_dir)))
    return 0


def cmd_show(args: argparse.Namespace) -> int:
    target = Path(args.path)
    if target.is_dir():
        if not args.task:
            raise ValueError("show RUN_DIR needs --task")
        found = [
            r for r in records.read(target)
            if r.get("task") == args.task
            and (args.arm is None or r.get("arm") == args.arm)
            and (args.sample is None or r.get("sample") == args.sample)
            and (args.attempt is None or r.get("attempt") == args.attempt)
        ]  # fmt: skip
        with_traj = [r for r in found if r.get("trajectory")]
        if not with_traj:
            raise ValueError(f"no recorded trajectory for task {args.task!r} in {target} "
                             f"({len(found)} attempts match; run with --trajectories)")
        heads = []
        for r in with_traj:
            data = trajectory.load(target / r["trajectory"])
            heads.append(f"# {r['family']}/{r['arm']}/{r['task']} sample {r['sample']} attempt {r['attempt']}: "
                         f"{r['verdict']} ({r.get('reason') or r.get('stop')}), {r['checker_calls']} checks, "
                         f"{r['turns']} turns, wall {r['wall_s']}s\n"
                         + trajectory.render(data, None if args.full else 2000, args.prompt))
        sys.stdout.write("\n".join(heads))
        return 0
    sys.stdout.write(trajectory.render(trajectory.load(target), None if args.full else 2000, args.prompt))
    return 0


def cmd_extend(args: argparse.Namespace, cfg: Config, run_attempt: RunAttempt | None = None) -> int:
    from lhlrun.extend import ExtendOptions, run_extend
    from lhlrun.harness import Limits

    opts = ExtendOptions(
        source=args.source, k=args.k, wall_s=args.wall_s, max_turns=args.max_turns,
        include_submitted=args.include_submitted, arms=_csv(args.arms), tasks=_csv(args.tasks),
        parallel=args.parallel, retries=args.retries,
    )
    grader = Grader(cfg, slots=LeanSlots(args.lean_slots))
    attempt_fn = run_attempt if run_attempt is not None else _harness_run_attempt()
    run_dir = Path(args.run_dir)
    condition = run_extend(cfg.root, run_dir, opts, attempt_fn, grader, Limits())
    summary = records.summarize(run_dir)
    _print_json({k: v for k, v in summary.items() if k.endswith("/" + condition) or k.endswith("/" + args.source)})
    return 0


def parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="python -m lhlrun", description="LHL evaluation runner")
    sub = p.add_subparsers(dest="command", required=True)
    for name in ("grade", "check"):
        g = sub.add_parser(name, help=f"{name} one submission")
        g.add_argument("task")
        g.add_argument("file")
    t = sub.add_parser("tasks", help="list tasks")
    t.add_argument("--family")
    t.add_argument("--arm")
    r = sub.add_parser("run", help="one arm, family and model through the agent harness")
    r.add_argument("--arm", required=True)
    r.add_argument("--family", required=True)
    r.add_argument("--model", default=os.environ.get("LHL_MODEL", ""))
    r.add_argument("--budget", type=int, default=25)
    w = sub.add_parser("sweep", help="arms x families x models x k x samples, resumable")
    w.add_argument("--arms", required=True)
    w.add_argument("--families", required=True)
    w.add_argument("--models", default=os.environ.get("LHL_MODEL", ""))
    w.add_argument("--k", default="25", help="checker budgets, comma-separated (condition refine@k)")
    for q in (r, w):
        q.add_argument("--tasks")
        q.add_argument("--samples", type=int, default=1)
        q.add_argument("--adapter", choices=("lhl-harness", "api", "mock"), default="lhl-harness")
        q.add_argument("--wire", choices=("responses", "messages"), default=os.environ.get("LHL_WIRE"))
        q.add_argument("--parallel", type=int, default=8, help="attempts at once (model calls)")
        q.add_argument("--lean-slots", type=int, default=None,
                       help="grading processes at once (default $LHL_LEAN_SLOTS or cores/4)")
        q.add_argument("--retries", type=int, default=2, help="retries of an error verdict")
        q.add_argument("--run-id", help="resume this run, or name a new one")
        q.add_argument("--runs-dir", default="runs")
        q.add_argument("--force", action="store_true", help="resume despite changed provenance")
        q.add_argument("--wall-s", type=float, help="wall limit in active seconds (default 900; named in the condition)")
        q.add_argument("--max-turns", type=int, help="turn limit (default 120; named in the condition)")
        q.add_argument("--trajectories", action="store_true",
                       help="keep each attempt's conversation under RUN_DIR/trajectories/")
    s = sub.add_parser("summary", help="summarize a run directory")
    s.add_argument("run_dir")
    e = sub.add_parser("extend", help="continue finished attempts under larger limits")
    e.add_argument("run_dir")
    e.add_argument("--from", dest="source", required=True, help="the condition to extend (refine@K)")
    e.add_argument("--k", type=int, help="the new check budget (announced to the model)")
    e.add_argument("--wall-s", type=float, help="the new wall limit, in active seconds")
    e.add_argument("--max-turns", type=int, help="the new turn limit")
    e.add_argument("--include-submitted", action="store_true",
                   help="also resume attempts that ended on their own without a pass")
    e.add_argument("--arms")
    e.add_argument("--tasks")
    e.add_argument("--parallel", type=int, default=6)
    e.add_argument("--lean-slots", type=int, default=None)
    e.add_argument("--retries", type=int, default=2)
    v = sub.add_parser("show", help="print a recorded trajectory")
    v.add_argument("path", help="a trajectory file, or a run directory with --task")
    v.add_argument("--task")
    v.add_argument("--arm")
    v.add_argument("--sample", type=int)
    v.add_argument("--attempt", type=int)
    v.add_argument("--full", action="store_true", help="do not clip long blocks")
    v.add_argument("--prompt", action="store_true", help="show the system prompt and first message")
    return p


def main(argv: Sequence[str] | None = None) -> int:
    args = parser().parse_args(argv)
    if args.command == "show":
        try:
            return cmd_show(args)
        except (OSError, ValueError) as e:
            print(f"error: {e}", file=sys.stderr)
            return 2
    cfg = Config.from_env()
    try:
        if args.command in ("grade", "check"):
            return cmd_grade(args, cfg)
        if args.command == "tasks":
            return cmd_tasks(args, cfg)
        if args.command in ("run", "sweep"):
            return cmd_sweep(args, cfg)
        if args.command == "extend":
            return cmd_extend(args, cfg)
        return cmd_summary(args, cfg)
    except SandboxUnavailable as e:
        print(f"refusing to run: {e}", file=sys.stderr)
        return 2
    except (tasks.TaskError, SweepError, OSError, ValueError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
