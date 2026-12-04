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

"""Sweeps: every arm × family × model × checker budget × sample, resumable.

* **Plan.** One attempt spec per (task of the family and arm, model, `k`,
  sample); the condition is `refine@k`.
* **Pools.** A bounded thread pool runs attempts (`parallel`: the model
  calls); the grading processes they start share the Lean slots
  (`lhlrun.slots`, default cores / 4, across every run of the user).
* **Resume.** A run is a directory `runs/<run_id>`.  A sample whose last
  recorded attempt is final is skipped; one whose last attempt is
  retryable continues with the next attempt number.
* **Retries.** An attempt is retried when its verdict is `error` or it
  stopped on `rate_limit`, `http_error` or `harness_error`, at most
  `retries` times, with a linear back-off.  Each try is its own write-once
  line; a retry lists the earlier tries in `retries`.  Summaries count the
  last try of each sample.
* **Provenance.** `runs/<run_id>/provenance.json`, written at the first
  start: protocol, toolchain, library sha, runner sha, comparator and
  lean4export revisions, prompt hashes, Python, bwrap.  A resume with a
  different protocol, toolchain, library or comparator is refused.
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import platform
import subprocess
import sys
import threading
import time
import traceback
from collections.abc import Callable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, TextIO

from lhlrun import records, tasks
from lhlrun.config import Config
from lhlrun.fsutil import atomic_write
from lhlrun.grade import Grader
from lhlrun.records import AttemptRecord
from lhlrun.tasks import Task

RunAttempt = Callable[..., AttemptRecord]

RETRY_STOPS = ("rate_limit", "http_error", "harness_error")
#: Provenance fields a resumed run must share with its first start.
PINNED = ("protocol", "toolchain", "library_sha", "comparator_revision", "lean4export_revision")


class SweepError(RuntimeError):
    """A sweep that cannot start (nothing to run, or a mismatched resume)."""


@dataclass(frozen=True)
class AttemptSpec:
    task: Task
    model: str
    k: int
    sample: int
    one_shot: bool = False
    #: Non-default limits, part of the condition's name (``refine@k,wall=S,turns=N``).
    wall_s: float | None = None
    max_turns: int | None = None

    @property
    def condition(self) -> str:
        if self.one_shot:
            return "one-shot"
        name = f"refine@{self.k}"
        if self.wall_s is not None:
            name += f",wall={self.wall_s:g}"
        if self.max_turns is not None:
            name += f",turns={self.max_turns}"
        return name

    def sample_key(self) -> tuple[Any, ...]:
        return (self.task.family, self.task.arm, self.task.bench, self.model, self.condition, self.sample)


@dataclass
class SweepOptions:
    arms: Sequence[str]
    families: Sequence[str]
    models: Sequence[str]
    samples: int = 1
    ks: Sequence[int] = (25,)
    adapter: str = "lhl-harness"
    wire: str | None = None
    parallel: int = 8
    retries: int = 2
    retry_backoff_s: float = 10.0
    tasks: Sequence[str] = ()
    run_id: str = ""
    runs_dir: Path = Path("runs")
    force: bool = False
    #: Keep each attempt's trajectory (`lhlrun.trajectory`; off by default).
    trajectories: bool = False
    #: Non-default wall (active seconds) and turn limits; named in the condition.
    wall_s: float | None = None
    max_turns: int | None = None
    extra: dict[str, Any] = field(default_factory=dict)


def plan(root: Path, opts: SweepOptions) -> list[AttemptSpec]:
    """`--adapter api` is one-shot: one condition, `one-shot`, budget 0."""
    wanted = set(opts.tasks)
    one_shot = opts.adapter == "api"
    ks = [0] if one_shot else list(opts.ks)
    specs: list[AttemptSpec] = []
    for arm in opts.arms:
        for family in opts.families:
            for task in tasks.select(root, family, arm):
                if wanted and task.bench not in wanted and task.id not in wanted:
                    continue
                for model in opts.models:
                    for k in ks:
                        for sample in range(opts.samples):
                            specs.append(AttemptSpec(task, model, k, sample, one_shot,
                                                     opts.wall_s, opts.max_turns))
    return specs


def retryable(rec: dict[str, Any]) -> bool:
    return rec.get("verdict") == "error" or rec.get("stop") in RETRY_STOPS


# -- provenance ------------------------------------------------------------


def _sha_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prompt_hashes(root: Path) -> dict[str, str]:
    """sha256 of every prompt file (`prompts/`, `runner/prompts/`, `docs/arms/`)."""
    out: dict[str, str] = {}
    for d in (root / "prompts", root / "runner" / "prompts", root / "docs" / "arms"):
        if d.is_dir():
            for f in sorted(p for p in d.rglob("*") if p.is_file()):
                out[str(f.relative_to(root))] = _sha_file(f)
    return out


def _read_rev(path: Path | None) -> str | None:
    if path is None or not path.exists():
        return None
    return path.read_text().strip() or None


def runner_sha(root: Path) -> str:
    """The git tree of `runner/`, `-dirty` when it has local changes."""
    try:
        tree = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD:runner"],
                              check=True, capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "-C", str(root), "status", "--porcelain", "--", "runner"],
                               check=True, capture_output=True, text=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return "unknown"
    return f"{tree}-dirty" if dirty else tree


def condition_limits(cfg: Config) -> dict[str, Any]:
    """The limits of the condition: the harness's defaults (the sweep passes
    none) and the grader's."""
    out: dict[str, Any] = {}
    try:
        from lhlrun.harness import Limits
        out.update(dataclasses.asdict(Limits()))
        out.pop("k", None)
    except ImportError:
        pass
    out.update({"memory_mb": cfg.memory_mb, "check_timeout_s": cfg.check_timeout_s,
                "comparator_timeout_s": cfg.comparator_timeout_s})
    return out


def provenance(cfg: Config, grader: Grader, opts: SweepOptions) -> dict[str, Any]:
    cmp = cfg.comparator_dir
    return {
        "protocol": cfg.protocol,
        "toolchain": cfg.toolchain,
        "library_sha": cfg.library_sha,
        "harness_sha": runner_sha(cfg.root),
        "comparator_revision": _read_rev(cmp / "revision" if cmp else None),
        "lean4export_revision": _read_rev(cmp / "lean4export-revision" if cmp else None),
        "prompts": prompt_hashes(cfg.root),
        "python": platform.python_version(),
        "sandbox": grader.sandbox.version(),
        "limits": condition_limits(cfg),
        "lean_slots": grader.slots.count if grader.slots else None,
        "sweep": {
            "arms": list(opts.arms), "families": list(opts.families), "models": list(opts.models),
            "samples": opts.samples, "ks": list(opts.ks), "adapter": opts.adapter, "wire": opts.wire,
            "retries": opts.retries, "trajectories": opts.trajectories,
            "wall_s": opts.wall_s, "max_turns": opts.max_turns, **opts.extra,
        },
    }


def write_or_check_provenance(run_dir: Path, prov: dict[str, Any], force: bool) -> dict[str, Any]:
    path = run_dir / "provenance.json"
    if path.exists():
        old = json.loads(path.read_text())
        diff = [k for k in PINNED if old.get(k) != prov.get(k)]
        if diff and not force:
            raise SweepError(f"cannot resume {run_dir}: {', '.join(diff)} changed "
                             f"({ {k: (old.get(k), prov.get(k)) for k in diff} }); use --force")
        return dict(old)
    atomic_write(path, json.dumps(prov, indent=2, sort_keys=True).encode("utf-8"))
    return prov


# -- running ---------------------------------------------------------------


class Progress:
    def __init__(self, total: int, out: TextIO) -> None:
        self.total, self.out = total, out
        self.done = 0
        self.running = 0
        self.counts = {v: 0 for v in records.VERDICTS}
        self.t0 = time.monotonic()
        self.lock = threading.Lock()

    def start(self) -> None:
        with self.lock:
            self.running += 1

    def finish(self, spec: AttemptSpec, verdict: str, attempt: int) -> None:
        with self.lock:
            self.running -= 1
            self.done += 1
            self.counts[verdict] = self.counts.get(verdict, 0) + 1
            elapsed = time.monotonic() - self.t0
            eta = elapsed / self.done * (self.total - self.done)
            counts = " ".join(f"{v} {n}" for v, n in self.counts.items())
            retry = f" (try {attempt})" if attempt > 1 else ""
            print(f"[{self.done}/{self.total}] {counts} | running {self.running} | "
                  f"{elapsed:.0f}s, eta {eta:.0f}s | {spec.task.id} {spec.model} {spec.condition} "
                  f"#{spec.sample}: {verdict}{retry}", file=self.out, flush=True)


def _limits_kw(spec: AttemptSpec) -> dict[str, Any]:
    """``limits=`` for an attempt whose condition names non-default limits."""
    if spec.wall_s is None and spec.max_turns is None:
        return {}
    from lhlrun.harness import Limits

    base = Limits()
    return {"limits": dataclasses.replace(
        base, k=spec.k,
        wall_s=spec.wall_s if spec.wall_s is not None else base.wall_s,
        max_turns=spec.max_turns if spec.max_turns is not None else base.max_turns)}


def _error_record(spec: AttemptSpec, opts: SweepOptions, run_id: str, attempt: int, exc: BaseException) -> AttemptRecord:
    return AttemptRecord(
        run_id=run_id, task=spec.task.bench, family=spec.task.family, arm=spec.task.arm,
        sample=spec.sample, attempt=attempt, adapter=opts.adapter, model=spec.model, wire=opts.wire,
        condition=spec.condition, verdict="error", reason=f"harness: {type(exc).__name__}: {exc}"[:300],
        stop="harness_error", checker_budget=spec.k,
        diagnostics=records.excerpt("".join(traceback.format_exception(exc))),
    )


def _fill_provenance(rec: AttemptRecord, prov: dict[str, Any]) -> None:
    p = rec.provenance
    p.protocol = p.protocol or prov["protocol"]
    p.toolchain = p.toolchain or prov["toolchain"]
    p.library_sha = p.library_sha or prov["library_sha"]
    p.harness_sha = p.harness_sha or prov["harness_sha"]
    p.sandbox = p.sandbox or prov["sandbox"]
    if not p.limits:
        p.limits = dict(prov.get("limits", {}))


def run_sweep(
    cfg: Config,
    grader: Grader,
    opts: SweepOptions,
    run_attempt: RunAttempt,
    out: TextIO | None = None,
    sleep: Callable[[float], None] = time.sleep,
) -> Path:
    """Run (or resume) a sweep; returns its run directory."""
    out = sys.stderr if out is None else out
    specs = plan(cfg.root, opts)
    if not specs:
        raise SweepError(f"no task for arms={list(opts.arms)} families={list(opts.families)}")
    run_dir = opts.runs_dir / opts.run_id
    prov = write_or_check_provenance(run_dir, provenance(cfg, grader, opts), opts.force)

    last: dict[tuple[Any, ...], list[dict[str, Any]]] = {}
    for rec in records.read(run_dir):
        last.setdefault(records.sample_key(rec), []).append(rec)
    todo: list[tuple[AttemptSpec, list[dict[str, Any]]]] = []
    for spec in specs:
        prior = sorted(last.get(spec.sample_key(), []), key=lambda r: r.get("attempt", 1))
        if prior and (not retryable(prior[-1]) or len(prior) > opts.retries):
            continue
        todo.append((spec, prior))
    print(f"run {opts.run_id}: {len(specs)} attempts planned, {len(specs) - len(todo)} already recorded, "
          f"{len(todo)} to run ({opts.parallel} in parallel, "
          f"{grader.slots.count if grader.slots else 'unbounded'} Lean slots)", file=out, flush=True)
    progress = Progress(len(todo), out)

    def job(spec: AttemptSpec, prior: list[dict[str, Any]]) -> None:
        progress.start()
        tries = [{"attempt": r.get("attempt"), "verdict": r.get("verdict"), "reason": r.get("reason"),
                  "stop": r.get("stop")} for r in prior]
        attempt = len(prior) + 1
        while True:
            try:
                rec = run_attempt(
                    task=spec.task, arm=spec.task.arm, model=spec.model, adapter=opts.adapter,
                    wire=opts.wire, sample=spec.sample, attempt=attempt, run_id=opts.run_id,
                    condition=spec.condition, checker_budget=spec.k, grader=grader,
                    trajectory=opts.trajectories, **_limits_kw(spec),
                )
            except Exception as exc:  # the harness crashed: record it, as an error
                rec = _error_record(spec, opts, opts.run_id, attempt, exc)
            rec.attempt, rec.retries = attempt, list(tries)
            _fill_provenance(rec, prov)
            records.write(run_dir, rec)
            d = rec.to_json()
            if not retryable(d) or attempt > opts.retries:
                progress.finish(spec, rec.verdict, attempt)
                return
            tries.append({"attempt": attempt, "verdict": rec.verdict, "reason": rec.reason, "stop": rec.stop})
            sleep(opts.retry_backoff_s * attempt)
            attempt += 1

    with ThreadPoolExecutor(max_workers=max(1, opts.parallel)) as pool:
        futures = [pool.submit(job, spec, prior) for spec, prior in todo]
        for f in futures:
            f.result()
    return run_dir
