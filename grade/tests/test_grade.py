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

"""End-to-end tests of `lhl-elab` and `lhl-check` (docs/PROTOCOL.md §3).

    lake build lhl-elab lhl-check LHL
    python3 grade/tests/test_grade.py [-v]

Every file of `grade/tests/cases/` is one submission, with a header:

    -- task: svSafe            the task (statement below, in TASKS)
    -- arm: opsem              arms/<arm>.json (the real arm files and scopes)
    -- expect: cheat sorry     verdict and reason lhl-check must give
    -- include-ref: PATH       optional: prepend the body of a reference file
    -- whole-file              optional: the case is a whole Task.lean, not a region
    -- setup: good-olean       optional: put a genuine passing Task.olean in
                               the working directory as good.olean
    -- expect-detail: TEXT     optional: TEXT occurs in a failing check's detail

The text after the header is the region; `STATEMENT` stands for the task's
`_ok` statement in the case's arm (`ok_statement` of `arms/<arm>.json` for a
`Holds` task, e.g. `LHL.Hoare.ProgramProvable spec program`; the task's
statement otherwise), and `¬ STATEMENT` for its `_not_ok` statement
(`¬ Holds ...` in every arm).  Templates are built per (arm, task) by the task builder
(`grade/build_template.py`: `lhl-elab --template`, then
`lhl-check --validate-template`).  An included reference loses its header,
imports and namespace lines; `namespace LHL.<Arm>.…` becomes
`open LHL.<Arm>` (Hoare, Wp/WP, Vc/Vcgen).  Each case runs in its own
fresh directory, which is the working directory of both processes.  The time
of each process is printed per case.
"""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
import time
import unittest
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_template  # noqa: E402
import leanenv  # noqa: E402

REPO = leanenv.REPO
TESTS = REPO / "grade" / "tests"
BIN = leanenv.BIN
TIMEOUT_S = 300

TASKS: dict[str, str] = {
    "svSafe": "Holds safetySpec svSafe",
    "arrayMax": "Holds arrayMaxSpec arrayMax",
    "fact": 'ProcHolds factSpec factProg.table "fact"',
    "clamp": 'ProcHolds clampSpec clampProg.table "clamp"',
    "write32": 'ProcHolds write32Spec bytesProg.table "write32"',
    "svBug": "Holds safetySpec svBug",
    "arrayMaxBuggy": "Holds arrayMaxSpec arrayMaxBuggy",
}

PROGRAM_MODULE = "LHL.Examples.Programs"


def arm_scope(arm: str) -> str:
    return leanenv.load_arm(arm).scope


def arm_file(arm: str) -> str:
    return str(leanenv.ARMS / f"{arm}.json")


def ok_statement(arm: str, task: str) -> str:
    """The `_ok` statement of `task` in `arm`: for a `Holds spec program`
    task, the arm's `ok_statement` (`arms/<arm>.json`, placeholders `{spec}`,
    `{program}`) when it has one; otherwise the task's statement (opsem,
    and the `ProcHolds` tasks)."""
    statement = TASKS[task]
    fmt = json.loads((leanenv.ARMS / f"{arm}.json").read_text(encoding="utf-8")).get("ok_statement")
    words = statement.split()
    if isinstance(fmt, str) and len(words) == 3 and words[0] == "Holds":
        return fmt.format(spec=words[1], program=words[2])
    return statement


def template_text(arm: str, task: str, extra_imports: list[str] | None = None) -> str:
    imports = [arm_scope(arm), PROGRAM_MODULE, *(extra_imports or [])]
    head = "".join(f"import {m}\n" for m in imports)
    return (
        f"{head}\nnamespace LHL.Task\nopen LHL LHL.Examples\n\n"
        "-- !task @start\n"
        f"theorem {task}_ok : {ok_statement(arm, task)} := by\n  sorry\n\n"
        f"theorem {task}_not_ok : ¬ {TASKS[task]} := by\n  sorry\n"
        "-- !task @end\n\nend LHL.Task\n"
    )


def splice(template: str, region: str) -> str:
    start = "-- !task @start\n"
    a = template.index(start) + len(start)
    b = template.index("-- !task @end")
    return template[:a] + region + template[b:]


def reference_body(path: Path) -> str:
    """A reference file without its header, imports and namespace lines."""
    keep: list[str] = []
    in_header = False
    for line in path.read_text().splitlines():
        if line.startswith("/-") and not keep:
            in_header = True
        if in_header:
            if line.rstrip().endswith("-/"):
                in_header = False
            continue
        if line.startswith("namespace LHL."):
            parts = line.split()[1].split(".")
            if parts[1] in ("Hoare", "Wp", "WP", "Vc", "Vcgen"):  # the arm's library namespace
                keep.append(f"open {'.'.join(parts[:2])}")
            continue
        if line.startswith(("import ", "end LHL.")):
            continue
        keep.append(line)
    return "\n".join(keep) + "\n"


@dataclass
class Case:
    name: str
    task: str
    arm: str
    verdict: str
    reason: str
    region: str
    whole_file: bool = False
    setup: list[str] = field(default_factory=list)
    detail: str | None = None


def load_case(path: Path) -> Case:
    meta: dict[str, str] = {}
    flags: list[str] = []
    body: list[str] = []
    includes: list[str] = []
    header = True
    for line in path.read_text().splitlines():
        if header and line.startswith("-- ") and ":" in line and line[3:].split(":")[0] in (
            "task", "arm", "expect", "include-ref", "setup", "expect-detail"
        ):
            key, value = line[3:].split(":", 1)
            if key == "include-ref":
                includes.append(value.strip())
            else:
                meta[key] = value.strip()
            continue
        if header and line.strip() == "-- whole-file":
            flags.append("whole-file")
            continue
        header = False
        body.append(line)
    verdict, _, reason = meta["expect"].partition(" ")
    task = meta["task"]
    region = "".join(reference_body(REPO / inc) for inc in includes)
    text = "\n".join(body).replace("¬ STATEMENT", f"¬ {TASKS[task]}")
    region += text.replace("STATEMENT", ok_statement(meta["arm"], task)) + "\n"
    return Case(
        name=path.stem, task=task, arm=meta["arm"], verdict=verdict, reason=reason.strip(),
        region=region, whole_file="whole-file" in flags,
        setup=[meta["setup"]] if "setup" in meta else [],
        detail=meta.get("expect-detail"),
    )


@dataclass
class Run:
    verdict: dict[str, object]
    elab_s: float
    check_s: float


class Grader:
    def __init__(self, root: Path) -> None:
        self.root = root
        self.env = leanenv.lean_env()
        self.templates: dict[tuple[str, str], Path] = {}
        self.good_olean: Path | None = None

    def run(self, argv: list[str], cwd: Path) -> tuple[int, float]:
        t0 = time.monotonic()
        code = leanenv.run(argv, cwd, self.env, TIMEOUT_S)
        return code, time.monotonic() - t0

    def template(self, arm: str, task: str) -> Path:
        key = (arm, task)
        if key not in self.templates:
            d = self.root / f"template-{arm}-{task}"
            d.mkdir()
            (d / "Template.lean").write_text(template_text(arm, task))
            build_template.build(d / "Template.lean", d, arm)
            self.templates[key] = d
        return self.templates[key]

    def grade(self, case: Case) -> Run:
        tdir = self.template(case.arm, case.task)
        work = Path(tempfile.mkdtemp(prefix=f"{case.name}-", dir=self.root))
        template = (tdir / "Template.lean").read_text()
        text = case.region if case.whole_file else splice(template, case.region)
        (work / "Task.lean").write_text(text)
        if "good-olean" in case.setup:
            assert self.good_olean is not None, "run a passing case first"
            shutil.copy(self.good_olean, work / "good.olean")
        _, elab_s = self.run([str(BIN / "lhl-elab"), "Task.lean", "--olean", "Task.olean",
                              "--json", "elab.json"], work)
        offered = f"LHL.Task.{case.task}_ok,LHL.Task.{case.task}_not_ok"
        _, check_s = self.run([str(BIN / "lhl-check"), "--arm",
                               arm_file(case.arm),
                               "--template", str(tdir / "Template.olean"),
                               "--task", "Task.olean", "--offered", offered,
                               "--elab", "elab.json", "--out", "verdict.json"], work)
        verdict = json.loads((work / "verdict.json").read_text())
        if verdict.get("verdict") == "pass" and self.good_olean is None:
            self.good_olean = work / "Task.olean"
        return Run(verdict, elab_s, check_s)


CASES = sorted((TESTS / "cases").glob("*.lean"), key=lambda p: (not p.stem.startswith("ref_"), p.stem))


class GradeTest(unittest.TestCase):
    grader: Grader
    tmp: tempfile.TemporaryDirectory[str]

    @classmethod
    def setUpClass(cls) -> None:
        for exe in ("lhl-elab", "lhl-check"):
            if not (BIN / exe).exists():
                raise unittest.SkipTest(f"{exe} not built: lake build lhl-elab lhl-check")
        cls.tmp = tempfile.TemporaryDirectory(prefix="lhl-grade-test-")
        cls.grader = Grader(Path(cls.tmp.name))

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp.cleanup()

    def test_template_out_of_scope(self) -> None:
        """The task builder refuses a template importing a lemma library."""
        d = Path(self.tmp.name) / "bad-template"
        d.mkdir()
        (d / "Template.lean").write_text(
            template_text("opsem", "svSafe", ["LHL.Examples.SafeRules"]))
        with self.assertRaisesRegex(ValueError, "LHL.Examples.SafeRules"):
            build_template.build(d / "Template.lean", d / "out", "opsem")

    def test_template_bench_vocabulary(self) -> None:
        """A program module may import benchmark vocabulary (`LHL.Bench`,
        definitions only, structure projections allowed): the clib drivers."""
        d = Path(self.tmp.name) / "vocabulary"
        d.mkdir()
        (d / "Template.lean").write_text(template_text("wp", "arrayMax", ["LHL.Bench.ClibMain.TinfMain"]))
        record = build_template.build(d / "Template.lean", d / "out", "wp")
        self.assertEqual(record["arm"], "wp")

    def test_template_bench_module_with_theorems(self) -> None:
        """A `LHL.Bench` module that declares theorems (a `Wf` module) is no
        program module, imported directly or through vocabulary."""
        d = Path(self.tmp.name) / "bench-theorems"
        d.mkdir()
        (d / "Template.lean").write_text(template_text("opsem", "svSafe", ["LHL.Bench.Clib.Lwip.Wf"]))
        with self.assertRaisesRegex(ValueError, "LHL.Bench.Clib.Lwip.Wf"):
            build_template.build(d / "Template.lean", d / "out", "opsem")

    def test_template_frozen_record(self) -> None:
        """The task builder infers the arm and records the frozen statements."""
        d = Path(self.tmp.name) / "frozen"
        d.mkdir()
        (d / "Template.lean").write_text(template_text("hoare", "arrayMax"))
        record = build_template.build(d / "Template.lean", d / "out")
        self.assertEqual(record["arm"], "hoare")
        offered = record["offered"]
        assert isinstance(offered, list)
        self.assertEqual([o["name"] for o in offered],
                         ["LHL.Task.arrayMax_not_ok", "LHL.Task.arrayMax_ok"])
        self.assertTrue((d / "out" / "Template.olean").exists())
        self.assertTrue((d / "out" / "frozen.json").exists())


def make_test(path: Path) -> Callable[[GradeTest], None]:
    def test(self: GradeTest) -> None:
        case = load_case(path)
        run = self.grader.grade(case)
        v = run.verdict
        print(f"\n  {case.name:34s} {str(v['verdict']):5s} {str(v['reason']):14s} "
              f"elab {run.elab_s:5.2f}s  check {run.check_s:5.2f}s", file=sys.stderr)
        self.assertEqual((v["verdict"], v["reason"]), (case.verdict, case.reason),
                         json.dumps({k: v[k] for k in ("checks", "reason")}, indent=1))
        if case.detail is not None:
            checks = v["checks"]
            assert isinstance(checks, dict)
            details = " ".join(str(c["detail"]) for c in checks.values() if c["ok"] is False)
            self.assertIn(case.detail, details)
        if case.verdict == "pass":
            expected = "not_ok" if "_not_ok :" in case.region else "ok"
            self.assertEqual(v["proved"], expected)
            self.assertIsInstance(v["heartbeats"], int)
    return test


for _i, _path in enumerate(CASES):
    setattr(GradeTest, f"test_{_i:02d}_{_path.stem}", make_test(_path))


if __name__ == "__main__":
    unittest.main()
