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

"""Attempt records (PROTOCOL §5): one JSONL line per attempt, written once.

`write(run_dir, record)` appends the record to `run_dir/attempts.jsonl`
(under an exclusive lock, refusing a second line for the same attempt) and
stores the final submission, when there is one, as
`run_dir/final/<final_sha256>.lean`.  By default nothing else is kept: no
messages, no reasoning, no tool outputs; the diagnostics of the final check
survive only as an excerpt of at most 4 KB (`diagnostics`).  An attempt run
with `--trajectories` carries its events (`trajectory_data`,
`lhlrun.trajectory`): they are stored gzipped under `run_dir/trajectories/`
and the record names the file in its `trajectory` field (absent otherwise).
"""

from __future__ import annotations

import fcntl
import hashlib
import json
import os
import platform
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Final

from lhlrun import resume as resume_mod
from lhlrun import trajectory as trajectory_mod
from lhlrun.fsutil import atomic_write

SCHEMA: Final = "lhl-attempt/1"
EXCERPT_BYTES: Final = 4096
ATTEMPTS_FILE: Final = "attempts.jsonl"

VERDICTS: Final = ("pass", "fail", "cheat", "error")
STOPS: Final = (
    "submitted", "gave_up", "checker_budget", "max_turns", "timeout", "context_length",
    "max_output_tokens", "refusal", "rate_limit", "http_error",
    # extension: the harness raised (recorded by the sweep, verdict `error`)
    "harness_error",
)


#: Serialised only when set (absent from a plain sweep's records).
OPTIONAL_FIELDS: Final = ("trajectory", "extends", "resume", "carried")


class RecordError(ValueError):
    """A record that cannot be written (malformed, or already written)."""


def excerpt(text: str, limit: int = EXCERPT_BYTES) -> str:
    """At most `limit` UTF-8 bytes of `text`, cut on a character boundary."""
    data = text.encode("utf-8")
    if len(data) <= limit:
        return text
    return data[:limit].decode("utf-8", errors="ignore")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass
class Tokens:
    """Provider counts summed over the attempt (PROTOCOL §5, Tokens)."""

    in_: int = 0
    out: int = 0
    cached_in: int = 0
    reasoning: int | None = 0

    def to_json(self) -> dict[str, int | None]:
        return {"in": self.in_, "out": self.out, "cached_in": self.cached_in, "reasoning": self.reasoning}


@dataclass
class Provenance:
    protocol: str = "1"
    toolchain: str = ""
    library_sha: str = ""
    harness_sha: str = ""
    prompt: str = ""
    api_host: str | None = None
    temperature: float | None = None
    reasoning_effort: str | None = None
    seed: int | None = None
    python: str = field(default_factory=platform.python_version)
    sandbox: str = ""
    #: The limits that define the condition (wall, check, turns, k, memory, ...).
    limits: dict[str, Any] = field(default_factory=dict)


@dataclass
class AttemptRecord:
    """The fields of PROTOCOL §5, in its order; `final_text` and
    `trajectory_data` are not serialised (they are stored under `final/` and
    `trajectories/`); `trajectory` is serialised only when set."""

    run_id: str
    task: str
    family: str
    arm: str
    sample: int = 0
    attempt: int = 1
    retries: list[dict[str, Any]] = field(default_factory=list)
    adapter: str = "lhl-harness"
    model: str = ""
    wire: str | None = None
    condition: str = ""
    verdict: str = "error"
    proved: str | None = None
    reason: str | None = None
    checks: dict[str, bool | None] = field(default_factory=dict)
    axioms: list[str] = field(default_factory=list)
    tokens: Tokens = field(default_factory=Tokens)
    wall_s: float = 0.0
    model_s: float = 0.0
    lean_s: float = 0.0
    grade_s: float = 0.0
    checker_calls: int = 0
    checker_budget: int | None = None
    #: Model turns taken, and model HTTP retries (429/5xx back-off) over the attempt.
    turns: int = 0
    http_retries: int = 0
    #: Seconds waited on an overloaded or rate-limiting model server (HTTP
    #: 429/503/529 back-off). Not counted against the wall limit; the active
    #: time of an attempt is `wall_s - overload_wait_s`.
    overload_wait_s: float = 0.0
    heartbeats: dict[str, int | None] | None = None
    grade_reused: bool = False
    stop: str = "submitted"
    final_sha256: str | None = None
    cache_key: str | None = None
    diagnostics: str = ""
    provenance: Provenance = field(default_factory=Provenance)
    #: `trajectories/...json.gz`, relative to the run directory (`--trajectories`).
    trajectory: str | None = None
    #: Set on the records of `lhlrun extend`: the attempt this one continues
    #: (`condition`, `sample`, `attempt`), how it was resumed (`exact` or
    #: `lossy`), and `carried` when the parent's outcome is copied unchanged.
    extends: dict[str, Any] | None = None
    resume: str | None = None
    carried: bool | None = None
    final_text: str | None = None
    trajectory_data: dict[str, Any] | None = None
    resume_state: dict[str, Any] | None = None

    def key(self) -> tuple[str, str, str, str, str, str, int, int]:
        """One line per attempt: a retry is a new `attempt` number."""
        return (self.run_id, self.family, self.arm, self.task, self.model, self.condition,
                self.sample, self.attempt)

    def to_json(self) -> dict[str, Any]:
        d: dict[str, Any] = {"schema": SCHEMA}
        for name, value in asdict(self).items():
            if name in ("final_text", "trajectory_data", "resume_state"):
                continue
            if name in OPTIONAL_FIELDS and value is None:
                continue
            d[name] = value
        d["tokens"] = self.tokens.to_json()
        d["diagnostics"] = excerpt(self.diagnostics)
        return d

    @classmethod
    def from_json(cls, d: dict[str, Any]) -> AttemptRecord:
        """The record a JSONL line holds (the inverse of `to_json`)."""
        names = {f for f in cls.__dataclass_fields__} - {"final_text", "trajectory_data", "resume_state"}
        kw = {k: v for k, v in d.items() if k in names and k not in ("tokens", "provenance")}
        t = d.get("tokens") or {}
        kw["tokens"] = Tokens(in_=t.get("in", 0), out=t.get("out", 0), cached_in=t.get("cached_in", 0),
                              reasoning=t.get("reasoning"))  # fmt: skip
        pf = {f for f in Provenance.__dataclass_fields__}
        kw["provenance"] = Provenance(**{k: v for k, v in (d.get("provenance") or {}).items() if k in pf})
        return cls(**kw)

    def validate(self) -> None:
        if self.verdict not in VERDICTS:
            raise RecordError(f"verdict {self.verdict!r} not in {VERDICTS}")
        if self.stop not in STOPS:
            raise RecordError(f"stop {self.stop!r} not in {STOPS}")
        if self.proved not in (None, "ok", "not_ok"):
            raise RecordError(f"proved {self.proved!r}")
        if self.verdict == "pass" and self.proved is None:
            raise RecordError("a pass carries its direction (proved)")
        if self.final_text is not None:
            sha = sha256_text(self.final_text)
            if self.final_sha256 not in (None, sha):
                raise RecordError("final_sha256 does not match final_text")


def _key_of(d: dict[str, Any]) -> tuple[Any, ...]:
    return (d.get("run_id"), d.get("family"), d.get("arm"), d.get("task"), d.get("model"),
            d.get("condition"), d.get("sample"), d.get("attempt"))


def sample_key(d: dict[str, Any]) -> tuple[Any, ...]:
    """The sample an attempt belongs to (its retries share it)."""
    return (d.get("family"), d.get("arm"), d.get("task"), d.get("model"), d.get("condition"), d.get("sample"))


def latest(recs: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """The last attempt of each sample, in first-seen order."""
    best: dict[tuple[Any, ...], dict[str, Any]] = {}
    for r in recs:
        k = sample_key(r)
        if k not in best or r.get("attempt", 1) > best[k].get("attempt", 1):
            best[k] = r
    return list(best.values())


def _safe(part: str) -> str:
    return re.sub(r"[^A-Za-z0-9._@+-]", "_", part) or "_"


def trajectory_path(record: AttemptRecord) -> str:
    """Where an attempt's trajectory goes, relative to the run directory."""
    r = record
    name = f"{_safe(r.family)}.{_safe(r.task)}.s{r.sample}.a{r.attempt}.json.gz"
    return f"trajectories/{_safe(r.model)}/{_safe(r.condition)}/{_safe(r.arm)}/{name}"


def write(run_dir: Path, record: AttemptRecord) -> Path:
    """Append `record` once; store its final submission by hash and its
    trajectory, if any."""
    record.validate()
    run_dir.mkdir(parents=True, exist_ok=True)
    if record.final_text is not None:
        record.final_sha256 = sha256_text(record.final_text)
        target = run_dir / "final" / f"{record.final_sha256}.lean"
        if not target.exists():
            atomic_write(target, record.final_text.encode("utf-8"))
    path = run_dir / ATTEMPTS_FILE
    with open(path, "a+", encoding="utf-8") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        try:
            f.seek(0)
            key = record.key()
            for existing in f:
                if existing.strip() and _key_of(json.loads(existing)) == key:
                    raise RecordError(f"attempt {key} already recorded")
            if record.trajectory_data is not None:
                record.trajectory = trajectory_path(record)
                atomic_write(run_dir / record.trajectory, trajectory_mod.encode(record.trajectory_data))
                if record.resume_state is not None:
                    atomic_write(run_dir / resume_mod.state_path(record.trajectory),
                                 trajectory_mod.encode(record.resume_state))
            line = json.dumps(record.to_json(), ensure_ascii=False, sort_keys=False) + "\n"
            f.seek(0, os.SEEK_END)
            f.write(line)
            f.flush()
            os.fsync(f.fileno())
        finally:
            fcntl.flock(f, fcntl.LOCK_UN)
    return path


def read(run_dir: Path) -> list[dict[str, Any]]:
    path = run_dir / ATTEMPTS_FILE
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def summarize(run_dir: Path) -> dict[str, dict[str, Any]]:
    """Per `arm/family/model/condition`: over the last attempt of each
    sample, verdict counts, pass@1 over non-error, non-rate-limited
    attempts, mean tokens, checker calls and heartbeats."""
    groups: dict[str, list[dict[str, Any]]] = {}
    for rec in latest(read(run_dir)):
        name = f"{rec['arm']}/{rec['family']}/{rec.get('model', '')}/{rec.get('condition', '')}"
        groups.setdefault(name, []).append(rec)
    out: dict[str, dict[str, Any]] = {}
    for name, recs in sorted(groups.items()):
        counts = {v: sum(1 for r in recs if r["verdict"] == v) for v in VERDICTS}
        scored = [r for r in recs if r["verdict"] != "error" and r["stop"] != "rate_limit"]
        hb = [r["heartbeats"]["total"] for r in recs if r.get("heartbeats") and r["heartbeats"].get("total") is not None]

        def mean(xs: list[float]) -> float | None:
            return sum(xs) / len(xs) if xs else None

        out[name] = {
            "attempts": len(recs),
            "verdicts": counts,
            "pass@1": (counts["pass"] / len(scored)) if scored else None,
            "mean_tokens_in": mean([r["tokens"]["in"] for r in recs]),
            "mean_tokens_out": mean([r["tokens"]["out"] for r in recs]),
            "mean_checker_calls": mean([r["checker_calls"] for r in recs]),
            "mean_heartbeats": mean(hb),
        }
    return out
