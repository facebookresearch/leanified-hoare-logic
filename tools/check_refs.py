#!/usr/bin/env python3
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

"""Check the reference proofs through the real final grade.

    python3 tools/check_refs.py [--family F] [--arm A] [--bench B] [--jobs N] [--no-cache] [--complete] [--dry-run]

A reference is `refs/<family>/<arm>/<bench>.lean`: the *region* of a
solution (the text between the task markers; a whole file with markers is
accepted too, only its region counts).  Each reference is spliced into the
committed template of the task `family/arm/bench` (`tasks/manifest.jsonl`)
and graded by `lhlrun.grade.Grader.final`: `lhl-check` AND comparator, in
the grading sandbox (docs/PROTOCOL.md §3, §10.3), with the runner's
configuration (`LHL_COMPARATOR`, ...; docs/RUNNING.md §3).

The proved theorem must be the expected one: `<bench>_ok` or
`<bench>_not_ok` as recorded in `refs/<family>/expected.json` (or
`<bench>_ok` for a family without an expected-verdicts file).  The
expected verdicts live only there and here, never in templates or the
manifest.

One reference per program: a bench has exactly one reference, in any one
arm, graded against that arm's template; two references of one
`family/bench` are an error.  One proof suffices although the `_ok`
statement is arm-specific (`Holds` in opsem, `LHL.<M>.ProgramProvable` in
hoare/wp/vcgen, `ok_statement` of `arms/<arm>.json`): the library proves
`LHL.<M>.programProvable_iff_holds` for each method, so the `_ok`
statements of one program are equivalent across arms, and `_not_ok` is
`¬ Holds` in every arm.
Benches of the manifest without a reference are counted in the summary
(`--complete` makes them an error).

One line per reference, then a summary.  Exit 0 when every reference
passes as expected, 1 when one does not, 2 when no reference matches or
the installation is unusable.  At most `--jobs` (≤ 4) Lean or comparator
processes run at once.  Verdicts are cached as for any grade (the key
covers the spliced file, toolchain, library sha, arm and protocol);
`--no-cache` grades from scratch.
"""

from __future__ import annotations

import argparse
import json
import sys
import tempfile
import time
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from pathlib import Path
from typing import TextIO

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "runner"))

from lhlrun import tasks  # noqa: E402  # ty: ignore[unresolved-import]  # runner/ is on sys.path
from lhlrun.config import Config  # noqa: E402  # ty: ignore[unresolved-import]
from lhlrun.grade import Grader, VerdictCache  # noqa: E402  # ty: ignore[unresolved-import]
from lhlrun.sandbox import SandboxUnavailable  # noqa: E402  # ty: ignore[unresolved-import]
from lhlrun.slots import LeanSlots  # noqa: E402  # ty: ignore[unresolved-import]

MAX_JOBS = 4


@dataclass(frozen=True)
class Reference:
    family: str
    arm: str
    bench: str
    path: Path

    @property
    def id(self) -> str:
        return tasks.task_id(self.family, self.arm, self.bench)


@dataclass(frozen=True)
class Outcome:
    ref: Reference
    ok: bool
    line: str


def find_references(root: Path, family: str | None = None, arm: str | None = None,
                    bench: str | None = None) -> list[Reference]:
    """Every `refs/<family>/<arm>/<bench>.lean` matching the filters, sorted by id."""
    refs: list[Reference] = []
    for path in sorted((root / "refs").glob("*/*/*.lean")):
        r = Reference(family=path.parent.parent.name, arm=path.parent.name, bench=path.stem, path=path)
        if (family is None or r.family == family) and (arm is None or r.arm == arm) and (
                bench is None or r.bench == bench):
            refs.append(r)
    return refs


class NamesError(ValueError):
    """An unreadable names file."""


def expected_verdicts(root: Path, family: str) -> dict[str, str] | None:
    """bench -> `ok`/`not_ok` from `refs/<family>/expected.json`
    (mapping `{bench: "ok" | "not_ok"}`), or `None` without an
    expected-verdicts file."""
    path = root / "refs" / family / "expected.json"
    if not path.exists():
        return None
    try:
        data: object = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as e:
        raise NamesError(f"{path}: {e}") from None
    if not isinstance(data, dict):
        raise NamesError(f"{path}: not an object")
    out: dict[str, str] = {}
    for name, verdict in data.items():
        if not isinstance(name, str) or verdict not in ("ok", "not_ok"):
            raise NamesError(f"{path}: bad entry {name!r}: {verdict!r}")
        out[name] = verdict
        out[name[:1].lower() + name[1:]] = verdict
    return out


def expected_for(ref: Reference, names: dict[str, dict[str, str] | None]) -> str | None:
    table = names[ref.family]
    if table is None:
        return "ok"
    return table.get(ref.bench)


def check_one(root: Path, grader: Grader | None, ref: Reference, expected: str | None) -> Outcome:
    label = f"{ref.id:<45}"
    if expected is None:
        return Outcome(ref, False, f"FAIL {label} not in refs/{ref.family}/expected.json")
    try:
        task = tasks.load_task(root, ref.id)
    except tasks.TaskError as e:
        return Outcome(ref, False, f"FAIL {label} no task: {e}")
    if f"{ref.bench}_{expected}" not in task.offered:
        return Outcome(ref, False, f"FAIL {label} the task does not offer {ref.bench}_{expected}")
    if grader is None:
        return Outcome(ref, True, f"ok   {label} expects {expected:<6} (dry-run)")
    text = ref.path.read_text(encoding="utf-8")
    t0 = time.monotonic()
    res = grader.final(task, text)
    dt = time.monotonic() - t0
    cmp = res.comparator
    timing = f"{dt:.1f}s" + (f" (comparator {cmp.wall_s:.1f}s)" if cmp is not None else "")
    if res.verdict == "pass" and res.proved == expected:
        return Outcome(ref, True, f"ok   {label} proved {res.proved:<6} {timing}")
    if res.verdict == "pass":
        return Outcome(ref, False, f"FAIL {label} proved {res.proved}, expected {expected} {timing}")
    first = next((ln for ln in res.diagnostics.splitlines() if ln.strip()), "")
    return Outcome(ref, False, f"FAIL {label} {res.verdict}/{res.reason} {timing}"
                               + (f": {first[:200]}" if first else ""))


def run(root: Path, grader: Grader | None, refs: list[Reference], jobs: int, out: TextIO,
        complete: bool = False) -> int:
    if not refs:
        print("no reference matches", file=out)
        return 2
    try:
        names = {f: expected_verdicts(root, f) for f in sorted({r.family for r in refs})}
    except NamesError as e:
        print(f"error: {e}", file=out)
        return 2
    by_bench: dict[tuple[str, str], list[Reference]] = {}
    for r in refs:
        by_bench.setdefault((r.family, r.bench), []).append(r)
    dups = {k: v for k, v in by_bench.items() if len(v) > 1}
    for (fam, bench), rs in sorted(dups.items()):
        print(f"FAIL {fam}/{bench}: {len(rs)} references (one per program): "
              + ", ".join(r.arm for r in rs), file=out)
    failed = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for o in pool.map(lambda r: check_one(root, grader, r, expected_for(r, names)), refs):
            print(o.line, file=out, flush=True)
            failed += not o.ok
    missing = sorted(
        t.id for t in tasks.load_manifest(root).values()
        if t.family in {r.family for r in refs} and (t.family, t.bench) not in by_bench
    )
    benches_missing = sorted({i.rsplit("/", 1)[1] for i in missing})
    print(f"references: {len(refs)}, ok {len(refs) - failed}, failed {failed}, "
          f"duplicated benches {len(dups)}, benches without reference {len(benches_missing)}", file=out)
    if benches_missing and complete:
        print("without reference: " + " ".join(benches_missing), file=out)
    return 1 if failed or dups or (complete and benches_missing) else 0


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    p.add_argument("--family")
    p.add_argument("--arm")
    p.add_argument("--bench")
    p.add_argument("--jobs", type=int, default=2, help=f"references graded at once, also the Lean "
                                                       f"process bound (1..{MAX_JOBS})")
    p.add_argument("--no-cache", action="store_true", help="grade from scratch (fresh verdict cache)")
    p.add_argument("--complete", action="store_true", help="every bench of the selected families has a reference")
    p.add_argument("--dry-run", action="store_true",
                   help="validate reference index, expected verdicts and manifest entries without running Lean")
    args = p.parse_args(argv)
    if not 1 <= args.jobs <= MAX_JOBS:
        p.error(f"--jobs must be between 1 and {MAX_JOBS}")
    cfg = Config.from_env()
    refs = find_references(cfg.root, args.family, args.arm, args.bench)
    if args.dry_run:
        return run(cfg.root, None, refs, args.jobs, sys.stdout, args.complete)
    with tempfile.TemporaryDirectory(prefix="lhl-check-refs-") as tmp:
        if args.no_cache:
            cfg = replace(cfg, cache_dir=Path(tmp))
        try:
            grader = Grader(cfg, cache=VerdictCache(cfg.cache_dir), slots=LeanSlots(args.jobs))
        except SandboxUnavailable as e:
            print(f"refusing to run: {e}", file=sys.stderr)
            return 2
        return run(cfg.root, grader, refs, args.jobs, sys.stdout, args.complete)


if __name__ == "__main__":
    sys.exit(main())
