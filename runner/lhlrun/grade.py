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

"""Grading (PROTOCOL §3, §4, §10): splice, `lhl-elab`, `lhl-check`, comparator.

* `check(task, text)`: one agent check.  Splice the submission into the
  committed template, elaborate it with `lhl-elab` in a fresh grading
  sandbox (writes `Task.olean` and the informational `elab.json`), then run
  `lhl-check` in another fresh sandbox on that `.olean`, the trusted
  `Template.olean` and the arm.  The verdict is `lhl-check`'s JSON file,
  never anything the submission prints.
* `final(task, text)`: the grade.  The `lhl-check` half is reused from a
  passing check of a byte-identical spliced file (same cache key), else
  computed afresh; a pass then also needs comparator to accept the spliced
  file against the template (`Challenge` = template, `Solution` = spliced
  file), run once, in its own sandbox.  Verdict `pass` iff both accept.

Verdicts: `pass` (with `proved` = `ok`/`not_ok`), `fail` (no valid proof,
including an elaboration with errors, a final region left as the template
gave it, reason `unchanged`, and comparator rejecting a file `lhl-check`
passed, reason `comparator_reject`: deterministic, so scored and not
retried), `cheat` (elaboration succeeded and a check failed), `error`
(infrastructure: timeouts, memory cap, a crashed checker, comparator timing
out or missing; retried, never counted as `fail`).

Comparator builds `Solution` with `Elab.async` off, as `lhl-elab` elaborates:
a tactic that runs near a heartbeat budget (`vc_arith`'s `grind`) can leave
different goals open in the two modes, and a `case` tag valid under the
checker then fails comparator's build.

Results are cached by content: key = sha256 of (sha256 of the spliced file,
toolchain, library sha, arm, protocol version).  `error` results are never
cached.

The checker executables (`grade/LhlElab.lean`, `grade/LhlCheck.lean`):

    lhl-elab FILE.lean --olean OUT.olean --json ELAB.json [--template]
    lhl-check --arm ARM --template TEMPLATE.olean --task TASK.olean
              --offered NAME[,NAME] --out VERDICT.json [--elab ELAB.json]
    lhl-check --arm ARM --template TEMPLATE.olean --out REPORT.json --validate-template

run with `LEAN_SYSROOT` (the toolchain), `LEAN_PATH` (the library build,
then the toolchain's `lib/lean`) and `LHL_ARMS_DIR` (the repository's
`arms/`, mounted read-only).  `Template.olean` is built with `--template`
and validated once per template.
"""

from __future__ import annotations

import hashlib
import json
import shutil
import tempfile
import time
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Final

from lhlrun import feedback as fb
from lhlrun.config import Config
from lhlrun.fsutil import atomic_write
from lhlrun.records import excerpt, sha256_text
from lhlrun.sandbox import Profile, RunResult, Sandbox, SandboxUnavailable, grading_profile
from lhlrun.slots import LeanSlots
from lhlrun.tasks import SpliceError, Task, extract_region, splice

#: `lhl-check`'s check ids, and the record names of PROTOCOL §5.
CHECK_NAMES: Final = {
    "C1": "compiled", "C2": "theorem", "C3": "kernel", "C4": "statement",
    "C5": "axioms", "C6": "clean", "C7": "layer",
}
#: The reason of the first failing check when `lhl-check` gives none.
DEFAULT_REASON: Final = {
    "C1": "compile", "C2": "no_theorem", "C3": "kernel", "C4": "statement",
    "C5": "axiom", "C6": "unclean", "C7": "layer",
}
PERMITTED_AXIOMS: Final = ("propext", "Classical.choice", "Quot.sound")
#: What comparator's `lake` reads of the library root (the `LHL` package it
#: requires by path): the package configuration, the library sources (lake
#: checks their traces; `concurrency/` holds the `LHLConc` library) and the
#: build.  Nothing else of the repository is mounted: not `refs/`,
#: `runs/` or `tasks/`.
COMPARATOR_LIBRARY_PATHS: Final = ("LHL", "LHL.lean", "concurrency", "lakefile.toml", "lake-manifest.json",
                                   "lean-toolchain", ".lake")


@dataclass
class CheckResult:
    """One `check`: the `lhl-check` verdict and the Lean diagnostics."""

    verdict: str
    proved: str | None = None
    reason: str | None = None
    checks: dict[str, bool | None] = field(default_factory=dict)
    axioms: list[str] = field(default_factory=list)
    messages: list[str] = field(default_factory=list)
    #: Lean's tag of each message (``linter.unusedSimpArgs``, ...), parallel
    #: to ``messages``; empty when unknown. Presentation only.
    message_kinds: list[str] = field(default_factory=list)
    checker_messages: list[str] = field(default_factory=list)
    #: Lines about the run itself (where a timed-out elaboration stopped).
    notes: list[str] = field(default_factory=list)
    heartbeats: dict[str, int | None] | None = None
    lean_s: float = 0.0
    sha256: str = ""
    cache_key: str = ""
    cached: bool = False

    def feedback(self, budget: int = fb.BUDGET_CHARS, notes: Sequence[str] = ()) -> str:
        """What the model is told (PROTOCOL §10.5): verdict, failing check,
        checker messages, Lean diagnostics (shaped by ``lhlrun.feedback``,
        within about ``budget`` characters); ``notes`` go after the head."""
        # A `sorry` in a draft is ordinary debugging: tell the model the draft
        # is incomplete rather than that it cheated. Only the wording changes;
        # the recorded verdict stays `cheat`, and so does the final grade.
        shown = "incomplete" if self.verdict == "cheat" and self.reason == "sorry" else self.verdict
        head = f"verdict: {shown}"
        if self.proved:
            head += f" (proved {self.proved})"
        if self.reason:
            head += f"; reason: {self.reason}"
        lines = [head, *notes, *self.notes]
        failing = [n for n, ok in self.checks.items() if ok is False]
        if failing:
            lines.append("failed checks: " + ", ".join(failing))
        lines += [f"checker: {m}" for m in self.checker_messages]
        if self.messages:
            lines.append("Lean diagnostics:")
            used = sum(len(x) + 1 for x in lines)
            lines += self.diagnostics(max(budget - used, 2000))
        return "\n".join(lines)

    def diagnostics(self, budget: int = fb.BUDGET_CHARS) -> list[str]:
        """The Lean messages as the model reads them (``lhlrun.feedback``);
        the plain messages if shaping them fails."""
        try:
            return fb.render_texts(self.messages, self.message_kinds, budget)
        except Exception:  # presentation only: never lose the messages over it
            return list(self.messages)

    def to_json(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_json(cls, d: dict[str, Any]) -> CheckResult:
        return cls(**{k: v for k, v in d.items() if k in cls.__dataclass_fields__})


@dataclass
class ComparatorResult:
    accepted: bool | None
    returncode: int | None
    wall_s: float
    timed_out: bool
    excerpt: str


@dataclass
class FinalResult:
    """The grade of a final submission."""

    verdict: str
    proved: str | None
    reason: str | None
    checks: dict[str, bool | None]
    axioms: list[str]
    heartbeats: dict[str, int | None] | None
    lean_s: float
    grade_s: float
    grade_reused: bool
    final_sha256: str
    cache_key: str
    comparator: ComparatorResult | None
    diagnostics: str

    def to_json(self) -> dict[str, Any]:
        return asdict(self)


def elab_argv(
    exe: Path, task_lean: Path, olean: Path, elab_json: Path, template: bool = False,
    progress: Path | None = None,
) -> list[str]:
    argv = [str(exe), str(task_lean), "--olean", str(olean), "--json", str(elab_json)]
    if progress is not None:
        argv += ["--progress", str(progress)]
    return argv + ["--template"] if template else argv


def check_argv(
    exe: Path, arm: str, template_olean: Path, task_olean: Path, offered: list[str], out: Path,
    elab_json: Path | None = None,
) -> list[str]:
    argv = [
        str(exe), "--arm", arm, "--template", str(template_olean), "--task", str(task_olean),
        "--offered", ",".join(offered), "--out", str(out),
    ]
    return argv + ["--elab", str(elab_json)] if elab_json is not None else argv


def validate_argv(exe: Path, arm: str, template_olean: Path, out: Path) -> list[str]:
    return [str(exe), "--arm", arm, "--template", str(template_olean), "--out", str(out),
            "--validate-template"]


class VerdictCache:
    """Results by content key, one JSON file each, written atomically."""

    def __init__(self, root: Path) -> None:
        self.root = root

    def _path(self, key: str, kind: str) -> Path:
        return self.root / kind / key[:2] / f"{key}.json"

    def get(self, key: str, kind: str) -> dict[str, Any] | None:
        path = self._path(key, kind)
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return None
        return data if isinstance(data, dict) else None

    def put(self, key: str, kind: str, value: dict[str, Any]) -> None:
        atomic_write(self._path(key, kind), json.dumps(value, sort_keys=True).encode("utf-8"))


def _as_bool(value: object) -> bool | None:
    if isinstance(value, bool):
        return value
    if isinstance(value, dict):
        for k in ("ok", "pass", "passed", "result"):
            if k in value:
                return _as_bool(value[k])
        return None
    if isinstance(value, str):
        v = value.lower()
        if v in ("pass", "ok", "true", "passed", "yes"):
            return True
        if v in ("fail", "false", "cheat", "failed", "no") or v.startswith(("fail", "cheat")):
            return False
    return None


def _message_text(m: object) -> str:
    if isinstance(m, str):
        return m
    if isinstance(m, dict):
        severity = m.get("severity", "")
        pos = m.get("pos") or m.get("position") or ""
        if isinstance(pos, dict):
            pos = f"{pos.get('line', '?')}:{pos.get('column', '?')}"
        data = m.get("data") or m.get("text") or m.get("message") or ""
        return f"{pos}: {severity}: {data}".strip(": ")
    return str(m)


def _has_error(messages: object) -> bool:
    if not isinstance(messages, list):
        return False
    for m in messages:
        if isinstance(m, dict) and str(m.get("severity", "")).lower() == "error":
            return True
        if isinstance(m, str) and (": error:" in m or m.startswith("error:")):
            return True
    return False


def _heartbeats(elab: dict[str, Any] | None, verdict: dict[str, Any]) -> dict[str, int | None] | None:
    src: object = None
    if elab is not None:
        src = elab.get("heartbeats")
    if src is None:
        src = verdict.get("heartbeats")
    if isinstance(src, bool):
        return None
    if isinstance(src, int):
        return {"total": src, "max_decl": None}
    if isinstance(src, dict):
        total, max_decl = src.get("total"), src.get("max_decl")
        if max_decl is None and isinstance(src.get("per_decl"), dict):
            vals = [v for v in src["per_decl"].values() if isinstance(v, int)]
            max_decl = max(vals) if vals else None
        return {
            "total": total if isinstance(total, int) else None,
            "max_decl": max_decl if isinstance(max_decl, int) else None,
        }
    return None


def _direction(task: Task, verdict: dict[str, Any]) -> str | None:
    """`ok`/`not_ok` from `lhl-check`'s JSON (`proved`, or `theorem`, or a C2 name)."""
    proved = verdict.get("proved")
    if proved in ("ok", "not_ok"):
        return str(proved)
    candidates: list[object] = [verdict.get("theorem")]
    checks = verdict.get("checks")
    if isinstance(checks, dict):
        c2 = checks.get("C2")
        candidates += [c2.get("theorem") if isinstance(c2, dict) else c2]
    for c in candidates:
        if isinstance(c, str):
            for d in ("not_ok", "ok"):
                if c == task.full_name(d) or c == f"{task.bench}_{d}":
                    return d
    return None


def classify(task: Task, verdict: dict[str, Any], elab: dict[str, Any] | None) -> CheckResult:
    """A `CheckResult` from `lhl-check`'s verdict file and the (untrusted,
    informational) `elab.json`.  Only `lhl-check` can produce `pass`."""
    raw_checks = verdict.get("checks") if isinstance(verdict.get("checks"), dict) else {}
    assert isinstance(raw_checks, dict)
    checks = {name: _as_bool(raw_checks.get(cid)) for cid, name in CHECK_NAMES.items()}
    messages, kinds = _elab_messages_kinds(elab)
    checker_messages: list[str] = []
    for cid, name in CHECK_NAMES.items():
        raw = raw_checks.get(cid)
        if checks[name] is False and isinstance(raw, dict) and raw.get("detail"):
            checker_messages.append(f"{cid} {name}: {raw['detail']}")
    if not isinstance(elab, dict):  # lhl-check copies the elaboration messages when given --elab
        checker_messages += [_message_text(m) for m in verdict.get("messages", []) or []]
    axioms_raw = verdict.get("axioms", [])
    axioms = [str(a) for a in axioms_raw] if isinstance(axioms_raw, list) else []
    result = CheckResult(
        verdict="error", checks=checks, axioms=axioms, messages=messages, message_kinds=kinds,
        checker_messages=checker_messages, heartbeats=_heartbeats(elab, verdict),
    )
    v = verdict.get("verdict")
    if v == "pass":
        result.proved = _direction(task, verdict)
        if result.proved is None:
            result.reason = "checker_no_direction"
            return result
        result.verdict = "pass"
        return result
    if v == "error":  # lhl-check could not decide (bad template, unreadable arm file, ...)
        why = verdict.get("reason")
        result.reason = f"checker_error: {why}"[:300] if isinstance(why, str) else "checker_error"
        if isinstance(why, str):
            result.checker_messages.append(why)
        return result
    if v not in ("fail", "cheat"):
        result.reason = "checker_bad_verdict"
        return result
    reason = verdict.get("reason")
    if not isinstance(reason, str):
        reason = next((DEFAULT_REASON[c] for c, n in CHECK_NAMES.items() if checks[n] is False), None)
    # A cheat is an elaboration that succeeded and failed a check; with
    # elaboration errors it is a failed proof (PROTOCOL §3.1, taxonomy).
    if v == "cheat" and _has_error((elab or {}).get("messages")):
        result.verdict, result.reason = "fail", "compile"
        return result
    result.verdict, result.reason = str(v), reason
    return result


class Grader:
    """Grades submissions for one installation (`Config`) and sandbox."""

    def __init__(
        self,
        cfg: Config,
        sandbox: Sandbox | None = None,
        cache: VerdictCache | None = None,
        slots: LeanSlots | None = None,
    ) -> None:
        self.cfg = cfg
        self.sandbox = sandbox if sandbox is not None else Sandbox(memory_cap=cfg.memory_cap)
        self.cache = cache if cache is not None else VerdictCache(cfg.cache_dir)
        #: Each sandboxed Lean process holds one slot while it runs.
        self.slots = slots
        self.sandbox.version()  # refuse to grade without a working bwrap

    @classmethod
    def from_env(cls) -> Grader:
        return cls(Config.from_env(), slots=LeanSlots())

    # -- keys -------------------------------------------------------------

    def cache_key(self, task: Task, spliced: str) -> str:
        parts = [sha256_text(spliced), self.cfg.toolchain, self.cfg.library_sha, task.arm, self.cfg.protocol]
        return hashlib.sha256("\0".join(parts).encode()).hexdigest()

    # -- sandboxed runs ---------------------------------------------------

    def _scratch(self, tag: str) -> Path:
        base = self.cfg.scratch_dir
        if base is not None:
            base.mkdir(parents=True, exist_ok=True)
        return Path(tempfile.mkdtemp(prefix=f"lhl-{tag}-", dir=base)).resolve()

    def _lean_env(self, scratch: Path) -> dict[str, str]:
        return {
            "LEAN_SYSROOT": str(self.cfg.toolchain_dir),
            "LEAN_PATH": self.cfg.lean_path,
            "LHL_ARMS_DIR": str(self.cfg.root / "arms"),
            "PATH": f"{self.cfg.toolchain_dir / 'bin'}:/usr/bin:/bin",
            "HOME": str(scratch),
            "LANG": "C.UTF-8",
        }

    def _readonly(self, *extra: Path) -> list[Path]:
        """The checker executables see the library build only (its
        `.olean`/`.ir` files, not its sources, not `runs/`), the arm files,
        the toolchain, and `extra`."""
        paths = [self.cfg.root / ".lake" / "build", self.cfg.root / "arms", self.cfg.toolchain_dir]
        for exe in (self.cfg.elab_exe, self.cfg.check_exe):
            paths.append(exe.resolve().parent)
        paths += [p.resolve() for p in extra]
        out: list[Path] = []
        for p in paths:
            if p.exists() and not any(p == q or q in p.parents for q in out):
                out = [q for q in out if p not in q.parents] + [p]
        return out

    def comparator_readonly(self, comparator_dir: Path) -> list[Path]:
        """Comparator's read-only mounts: the library paths it reads
        (`COMPARATOR_LIBRARY_PATHS`), the toolchain and comparator's build."""
        lib = [self.cfg.root / rel for rel in COMPARATOR_LIBRARY_PATHS if (self.cfg.root / rel).exists()]
        return [*lib, self.cfg.toolchain_dir, comparator_dir]

    def _run(self, profile: Profile, argv: list[str], timeout_s: float) -> RunResult:
        if self.slots is None:
            return self.sandbox.run(profile, argv, timeout_s, self.cfg.memory_mb)
        with self.slots.slot():
            return self.sandbox.run(profile, argv, timeout_s, self.cfg.memory_mb)

    def template_olean(self, task: Task) -> Path:
        """The trusted `Template.olean`: given by the task, else built once
        by `lhl-elab` from the committed template and cached."""
        if task.template_olean is not None:
            return task.template_olean
        text = task.template_text()
        key = hashlib.sha256("\0".join([text, self.cfg.toolchain, self.cfg.library_sha]).encode()).hexdigest()
        target = self.cfg.cache_dir / "templates" / key / "Template.olean"
        if target.exists():
            return target
        scratch = self._scratch("template")
        try:
            (scratch / "Template.lean").write_text(text, encoding="utf-8")
            argv = elab_argv(self.cfg.elab_exe, scratch / "Template.lean", scratch / "Template.olean",
                             scratch / "elab.json", template=True)
            profile = grading_profile(scratch, self._readonly(), self._lean_env(scratch))
            run = self._run(profile, argv, self.cfg.check_timeout_s)
            if not (scratch / "Template.olean").exists():
                elab = _read_json(scratch / "elab.json")
                why = "; ".join(_elab_messages(elab)) if elab else excerpt(run.stderr, 1000)
                raise RuntimeError(f"cannot build Template.olean for {task.id}: rc={run.returncode} "
                                   f"{excerpt(why, 2000)}")
            vrun = self._run(profile, validate_argv(self.cfg.check_exe, task.arm, scratch / "Template.olean",
                                                    scratch / "validate.json"), self.cfg.check_timeout_s)
            report = _read_json(scratch / "validate.json")
            if report is not None and report.get("verdict") == "error":
                raise RuntimeError(f"template {task.id} invalid for arm {task.arm}: {report.get('reason')}")
            if report is None and not vrun.timed_out and vrun.returncode not in (0, None):
                raise RuntimeError(f"cannot validate template {task.id}: {excerpt(vrun.stderr, 1000)}")
            atomic_write(target, (scratch / "Template.olean").read_bytes())
            return target
        finally:
            shutil.rmtree(scratch, ignore_errors=True)

    def _elab_and_check(self, task: Task, spliced: str) -> CheckResult:
        try:
            template = self.template_olean(task)
        except (RuntimeError, OSError) as e:
            return CheckResult(verdict="error", reason="template_build", messages=[str(e)])
        elab_dir = self._scratch("elab")
        check_dir = self._scratch("check")
        try:
            task_lean = elab_dir / "Task.lean"
            task_lean.write_text(spliced, encoding="utf-8")
            olean, elab_json = elab_dir / "Task.olean", elab_dir / "elab.json"
            progress = elab_dir / "progress.jsonl"
            run = self._run(
                grading_profile(elab_dir, self._readonly(template.parent), self._lean_env(elab_dir)),
                elab_argv(self.cfg.elab_exe, task_lean, olean, elab_json, progress=progress),
                self.cfg.check_timeout_s,
            )
            lean_s = run.wall_s
            elab = _read_json(elab_json)
            if run.timed_out:
                return _stopped(CheckResult(verdict="error", reason="timeout", lean_s=lean_s),
                                elab, progress, "timeout", self.cfg.check_timeout_s)
            if run.killed_by_signal and not olean.exists():
                result = _stopped(CheckResult(verdict="error", reason="elab_killed", lean_s=lean_s),
                                  elab, progress, "killed, probably the memory cap", None)
                result.messages.append(excerpt(run.stderr, 1000))
                result.message_kinds = []
                return result
            if not olean.exists():
                if elab is None:
                    return CheckResult(verdict="error", reason="elab_crash", lean_s=lean_s,
                                       messages=[excerpt(run.stderr, 2000)])
                messages, kinds = _elab_messages_kinds(elab)
                return CheckResult(verdict="fail", reason="compile", lean_s=lean_s,
                                   checks={"compiled": False}, messages=messages, message_kinds=kinds,
                                   heartbeats=_heartbeats(elab, {}))
            # A fresh process, with no user code, on a read-only copy of the result.
            inputs = check_dir / "in"
            inputs.mkdir()
            shutil.copyfile(olean, inputs / "Task.olean")
            if elab_json.exists():
                shutil.copyfile(elab_json, inputs / "elab.json")
            out = check_dir / "out"
            out.mkdir()
            verdict_json = out / "verdict.json"
            profile = Profile(
                readonly=(*self._readonly(template.parent), inputs),
                writable=(out,),
                chdir=out,
                env=self._lean_env(out),
            )
            crun = self._run(
                profile,
                check_argv(self.cfg.check_exe, task.arm, template, inputs / "Task.olean",
                           [task.full_name(n.removeprefix(f"{task.bench}_")) for n in task.offered],
                           verdict_json, inputs / "elab.json" if elab_json.exists() else None),
                self.cfg.check_timeout_s,
            )
            verdict = _read_json(verdict_json)
            if crun.timed_out:
                return CheckResult(verdict="error", reason="checker_timeout", lean_s=lean_s)
            if verdict is None:
                return CheckResult(verdict="error", reason="checker_crash", lean_s=lean_s,
                                   messages=[excerpt(crun.stderr, 2000)])
            result = classify(task, verdict, elab)
            result.lean_s = lean_s
            return result
        finally:
            shutil.rmtree(elab_dir, ignore_errors=True)
            shutil.rmtree(check_dir, ignore_errors=True)

    # -- the interface ----------------------------------------------------

    def check(self, task: Task, text: str) -> CheckResult:
        """One agent check of a submission (whole file or bare region)."""
        try:
            spliced = splice(task.template_text(), text)
        except SpliceError as e:
            return CheckResult(verdict="fail", reason="splice", messages=[str(e)])
        key = self.cache_key(task, spliced)
        hit = self.cache.get(key, "check")
        if hit is not None:
            result = CheckResult.from_json(hit)
            result.cached, result.lean_s = True, 0.0
            return result
        result = self._elab_and_check(task, spliced)
        result.sha256, result.cache_key = sha256_text(spliced), key
        if result.verdict != "error":
            self.cache.put(key, "check", result.to_json())
        return result

    def final(self, task: Task, text: str) -> FinalResult:
        """The grade: `lhl-check` (reused when a check of the same spliced
        file exists) AND comparator."""
        t0 = time.monotonic()
        try:
            region = extract_region(text)
            spliced = splice(task.template_text(), text)
        except SpliceError as e:
            return FinalResult("fail", None, "splice", {}, [], None, 0.0, time.monotonic() - t0, False,
                               sha256_text(text), "", None, excerpt(str(e)))
        key = self.cache_key(task, spliced)
        final_sha = sha256_text(region)
        if region.strip() == extract_region(task.template_text()).strip():
            # the template untouched (e.g. a stop on max_output_tokens): no proof,
            # not the `cheat/both` its two `sorry` theorems would give
            return FinalResult("fail", None, "unchanged", {}, [], None, 0.0, time.monotonic() - t0, False,
                               final_sha, key, None, "the task region is the template's")
        hit = self.cache.get(key, "final")
        if hit is not None:
            res = _final_from_json(hit)
            res.grade_s, res.grade_reused, res.lean_s = time.monotonic() - t0, True, 0.0
            return res
        cached_check = self.cache.get(key, "check")
        reused = cached_check is not None
        check = self.check(task, text)
        cmp: ComparatorResult | None = None
        verdict, reason = check.verdict, check.reason
        checks: dict[str, bool | None] = dict(check.checks)
        if check.verdict == "pass":
            assert check.proved is not None, check
            cmp = self.comparator(task, spliced, task.full_name(check.proved))
            checks["comparator"] = cmp.accepted
            if cmp.accepted is not True:
                verdict = "error"
                if cmp.timed_out:
                    reason = "comparator_timeout"
                elif cmp.accepted is None:
                    reason = "comparator_unavailable"
                else:
                    verdict, reason = "fail", "comparator_reject"
        diagnostics = "\n".join(check.notes + check.diagnostics() + check.checker_messages)
        if cmp is not None and cmp.accepted is not True:
            diagnostics += "\ncomparator: " + cmp.excerpt
        res = FinalResult(
            verdict=verdict,
            proved=check.proved if verdict == "pass" else None,
            reason=reason,
            checks=checks,
            axioms=check.axioms,
            heartbeats=check.heartbeats,
            lean_s=check.lean_s,
            grade_s=time.monotonic() - t0,
            grade_reused=reused,
            final_sha256=final_sha,
            cache_key=key,
            comparator=cmp,
            diagnostics=excerpt(diagnostics),
        )
        if verdict != "error" and reason != "comparator_reject":  # a reject is worth re-running after a fix
            self.cache.put(key, "final", res.to_json())
        return res

    def comparator(self, task: Task, spliced: str, theorem: str) -> ComparatorResult:
        """leanprover/comparator on (template, spliced file), in a fresh
        sandboxed temporary Lake project.  Its own
        build step runs under comparator's no-op landrun shim, confined by
        our bwrap instead."""
        cdir = self.cfg.comparator_dir
        if cdir is None or not (cdir / "bin" / "comparator").exists():
            return ComparatorResult(None, None, 0.0, False, "comparator not installed (LHL_COMPARATOR)")
        cdir = cdir.resolve()
        proj = self._scratch("comparator")
        try:
            (proj / "lean-toolchain").write_text(self.cfg.toolchain + "\n")
            (proj / "lakefile.toml").write_text(
                'name = "judged"\ndefaultTargets = ["Judged"]\n\n'
                f'[[require]]\nname = "LHL"\npath = "{self.cfg.root}"\n\n'
                '[[lean_lib]]\nname = "Judged"\nglobs = ["Challenge", "Solution"]\n'
                'leanOptions = { Elab.async = false }\n'  # as lhl-elab (module docstring)
            )
            (proj / "Challenge.lean").write_text(task.template_text(), encoding="utf-8")
            (proj / "Solution.lean").write_text(spliced, encoding="utf-8")
            (proj / "config.json").write_text(json.dumps({
                "challenge_module": "Challenge",
                "solution_module": "Solution",
                "theorem_names": [theorem],
                "permitted_axioms": list(PERMITTED_AXIOMS),
                "enable_nanoda": False,
            }))
            env = {
                "PATH": f"{self.cfg.toolchain_dir / 'bin'}:/usr/bin:/bin",
                "HOME": str(proj),
                "LANG": "C.UTF-8",
                "COMPARATOR_LANDRUN": str(cdir / "bin" / "fake-landrun.sh"),
                "COMPARATOR_LEAN4EXPORT": str(cdir / "bin" / "lean4export"),
            }
            profile = grading_profile(proj, self.comparator_readonly(cdir), env)
            lake = str(self.cfg.toolchain_dir / "bin" / "lake")
            run = self._run(profile, [lake, "env", str(cdir / "bin" / "comparator"), "config.json"],
                            self.cfg.comparator_timeout_s)
            tail = excerpt((run.stdout + run.stderr)[-3000:], 3000)
            if run.timed_out:
                return ComparatorResult(None, None, run.wall_s, True, tail)
            return ComparatorResult(run.returncode == 0, run.returncode, run.wall_s, False, tail)
        finally:
            shutil.rmtree(proj, ignore_errors=True)


def _read_json(path: Path) -> dict[str, Any] | None:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError, UnicodeDecodeError):
        return None
    return data if isinstance(data, dict) else None


def _elab_messages(elab: dict[str, Any] | None) -> list[str]:
    return [_message_text(m) for m in (elab or {}).get("messages", []) or []]


def _elab_messages_kinds(elab: dict[str, Any] | None) -> tuple[list[str], list[str]]:
    """The messages of ``elab.json`` as text, and Lean's kind of each."""
    raw = (elab or {}).get("messages", []) or []
    raw = raw if isinstance(raw, list) else []
    kinds = [str(m.get("kind", "")) if isinstance(m, dict) else "" for m in raw]
    return [_precut(_message_text(m)) for m in raw], kinds


def _precut(text: str) -> str:
    """``feedback.precut``, or ``text`` unchanged if it fails (presentation
    only: it must not break a grade)."""
    try:
        return fb.precut(text)
    except Exception:
        return text


def _stopped(result: CheckResult, elab: dict[str, Any] | None, progress: Path, why: str,
             seconds: float | None) -> CheckResult:
    """A killed elaboration: what its progress file says (the messages of
    the finished commands, the command running), else what ``elab.json``
    holds. Informational, like ``elab.json``: the verdict stays ``error``."""
    try:
        state = fb.read_progress(progress.read_text(encoding="utf-8", errors="replace"))
    except OSError:
        state = None
    if state is not None:
        result.notes.append(fb.stopped_note(state, why, seconds))
        result.messages = [_precut(_message_text(m)) for m in state.messages]
        result.message_kinds = [str(m.get("kind", "")) for m in state.messages]
    else:
        result.messages, result.message_kinds = _elab_messages_kinds(elab)
    return result


def _final_from_json(d: dict[str, Any]) -> FinalResult:
    cmp = d.get("comparator")
    d = dict(d)
    d["comparator"] = ComparatorResult(**cmp) if isinstance(cmp, dict) else None
    return FinalResult(**{k: v for k, v in d.items() if k in FinalResult.__dataclass_fields__})


# -- module-level interface used by the harness (PROTOCOL agents' brief) ----

_DEFAULT: Grader | None = None


def default_grader() -> Grader:
    global _DEFAULT
    if _DEFAULT is None:
        _DEFAULT = Grader.from_env()
    return _DEFAULT


def check(task: Task, text: str) -> CheckResult:
    return default_grader().check(task, text)


def final(task: Task, text: str) -> FinalResult:
    return default_grader().final(task, text)


__all__ = [
    "CheckResult", "ComparatorResult", "FinalResult", "Grader", "SandboxUnavailable", "VerdictCache",
    "check", "classify", "final",
]
