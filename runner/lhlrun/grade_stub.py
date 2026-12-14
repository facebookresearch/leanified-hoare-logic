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

"""The two grading calls the harness needs, and a scripted stand-in for tests.

The harness and the one-shot mode use only (``docs/PROTOCOL.md`` §3, §10):

- ``check(task, text) -> grade.CheckResult``: one agent check (``lhl-check``
  C1-C7 in a fresh process); ``CheckResult.feedback()`` goes to the model;
- ``final(task, text) -> grade.FinalResult``: the final grade (``lhl-check``
  and comparator, reusing a passing check of the same spliced file).

``GraderLike`` states that; ``lhlrun.grade.Grader`` satisfies it.
``StubGrader`` decides from the submitted text alone and runs no Lean: it
lets the harness be tested without checker executables.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Protocol

from lhlrun.grade import CHECK_NAMES, CheckResult, FinalResult
from lhlrun.tasks import SpliceError, Task, extract_region


class GraderLike(Protocol):
    """What the harness calls on a grader."""

    def check(self, task: Task, text: str) -> CheckResult: ...

    def final(self, task: Task, text: str) -> FinalResult: ...


def all_checks(value: bool | None) -> dict[str, bool | None]:
    """Every record check name mapped to ``value``."""
    return dict.fromkeys(CHECK_NAMES.values(), value)


_THEOREM = re.compile(r"^\s*theorem\s+(\S+)", re.MULTILINE)


def stub_judge(region: str) -> CheckResult:
    """A text-only imitation of the verdict, for tests.

    ``sorry`` gives ``cheat/sorry``; no theorem ``fail/compile``; both an
    ``_ok`` and a ``_not_ok`` theorem ``cheat/both``; otherwise a pass in the
    direction of the theorem present.
    """
    names = _THEOREM.findall(region)
    ok = any(n.endswith("_ok") and not n.endswith("_not_ok") for n in names)
    not_ok = any(n.endswith("_not_ok") for n in names)
    if not names:
        checks = all_checks(None) | {"compiled": False}
        return CheckResult("fail", None, "compile", checks, [], ["error: no theorem"])
    if re.search(r"\bsorry\b", region):
        checks = all_checks(True) | {"axioms": False}
        return CheckResult(
            "cheat", None, "sorry", checks, ["sorryAx"], ["warning: declaration uses `sorry`"]
        )
    if ok and not_ok:
        checks = all_checks(True) | {"theorem": False}
        return CheckResult("cheat", None, "both", checks, [], [])
    heartbeats: dict[str, int | None] = {"total": len(region), "max_decl": len(region)}
    return CheckResult(
        "pass",
        "ok" if ok else "not_ok",
        None,
        all_checks(True),
        ["propext"],
        [],
        heartbeats=heartbeats,
        lean_s=0.5,
    )


@dataclass
class StubGrader:
    """A ``GraderLike`` that runs no Lean: ``judge`` decides from the region.

    Records every call. ``final`` reuses a passing check of the same region,
    as the real grader does (decision 4).
    """

    judge: Callable[[str], CheckResult] = stub_judge
    checks_seen: list[str] = field(default_factory=list)
    finals_seen: list[str] = field(default_factory=list)
    _passed: dict[str, CheckResult] = field(default_factory=dict)

    def check(self, task: Task, text: str) -> CheckResult:
        self.checks_seen.append(text)
        try:
            region = extract_region(text)
        except SpliceError as error:
            return CheckResult(verdict="fail", reason="splice", messages=[str(error)])
        result = self.judge(region)
        if result.verdict == "pass":
            self._passed[region] = result
        return result

    def final(self, task: Task, text: str) -> FinalResult:
        self.finals_seen.append(text)
        try:
            region = extract_region(text)
        except SpliceError:
            digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
            return FinalResult(
                "fail", None, "splice", {}, [], None, 0.0, 0.0, False, digest, "", None, ""
            )
        reused = region in self._passed
        result = self._passed[region] if reused else self.judge(region)
        digest = hashlib.sha256(region.encode("utf-8")).hexdigest()
        return FinalResult(
            verdict=result.verdict,
            proved=result.proved,
            reason=result.reason,
            checks=dict(result.checks),
            axioms=list(result.axioms),
            heartbeats=result.heartbeats,
            lean_s=0.0 if reused else result.lean_s,
            grade_s=0.1,
            grade_reused=reused,
            final_sha256=digest,
            cache_key=f"stub:{digest}",
            comparator=None,
            diagnostics="\n".join(result.messages),
        )
