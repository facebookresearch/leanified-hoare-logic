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

"""Tasks: metadata, committed templates, and the marker splice (PROTOCOL §2.1).

A task is `tasks/<family>/<arm>/<bench>.lean`, a template whose single
region between `-- !task @start` and `-- !task @end` holds the offered
theorems (`<bench>_ok` and `<bench>_not_ok`, or `<bench>_ok` alone) in
namespace `LHL.Task`.  One bench has one template per arm; the task id is
`family/arm/bench`.  Metadata comes from `tasks/manifest.jsonl`, one object
per task:

    {"family": "textbook", "arm": "opsem", "bench": "arrayMax",
     "template": "tasks/textbook/opsem/arrayMax.lean",
     "offered": ["arrayMax_ok", "arrayMax_not_ok"],
     "program_module": "LHL.Bench.Textbook.ArrayMax"}

`family`, `arm` and `bench` are required; `offered` defaults to the pair,
`template` to `tasks/<family>/<arm>/<bench>.lean`.  A template outside the
manifest is loaded from its path: arm = the arm whose scope module (field
`scope` of `arms/<arm>.json`) it imports, family = its grandparent
directory (the layout is `<family>/<arm>/<bench>.lean`), bench = its stem,
offered = the `<bench>_ok`/`<bench>_not_ok` theorems its region declares.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Final

START_MARKER: Final = "-- !task @start"
END_MARKER: Final = "-- !task @end"
TASK_NAMESPACE: Final = "LHL.Task"


def task_id(family: str, arm: str, bench: str) -> str:
    """The id of a task: `family/arm/bench`."""
    return f"{family}/{arm}/{bench}"


class TaskError(ValueError):
    """Malformed task metadata or template."""


class SpliceError(ValueError):
    """A submission whose region cannot be spliced (graded `fail`)."""


@dataclass(frozen=True)
class Task:
    family: str
    bench: str
    arm: str
    template: Path
    offered: tuple[str, ...]
    program_module: str | None = None
    #: A prebuilt trusted `Template.olean`; built and cached when `None`.
    template_olean: Path | None = None

    @property
    def id(self) -> str:
        return task_id(self.family, self.arm, self.bench)

    def template_text(self) -> str:
        return self.template.read_text(encoding="utf-8")

    def full_name(self, proved: str) -> str:
        """`LHL.Task.<bench>_ok` for `proved = "ok"`."""
        return f"{TASK_NAMESPACE}.{self.bench}_{proved}"


def marker_bounds(text: str, source: object) -> tuple[int, int]:
    """Offsets of the region strictly between the unique, ordered markers."""
    if text.count(START_MARKER) != 1 or text.count(END_MARKER) != 1:
        raise SpliceError(f"{source} must contain exactly one of each task marker")
    start = text.index(START_MARKER) + len(START_MARKER)
    end = text.index(END_MARKER)
    if start > end:
        raise SpliceError(f"task markers are out of order in {source}")
    return start, end


def extract_region(submission: str) -> str:
    """The region a submission supplies.

    A whole file carries both markers once, in order: its region is what
    lies between them (the rest of the file is ignored: the template's
    preamble is used).  A bare region carries no marker at all.  Anything
    else (one marker, a repeated or out-of-order marker) is refused.
    """
    has_start, has_end = START_MARKER in submission, END_MARKER in submission
    if not has_start and not has_end:
        return submission
    start, end = marker_bounds(submission, "the submission")
    return submission[start:end]


def splice(template_text: str, submission: str) -> str:
    """The graded file: the committed template with its region replaced."""
    region = extract_region(submission)
    if START_MARKER in region or END_MARKER in region:  # cannot happen; kept as the rule
        raise SpliceError("the region contains a task marker")
    start, end = marker_bounds(template_text, "the template")
    if not region.startswith("\n"):
        region = "\n" + region
    if not region.endswith("\n"):
        region = region + "\n"
    return template_text[:start] + region + template_text[end:]


def check_offered(bench: str, names: tuple[str, ...], source: object) -> tuple[str, ...]:
    pair = (f"{bench}_ok", f"{bench}_not_ok")
    if names not in (pair, pair[:1]):
        raise TaskError(f"{source} must offer {pair} or {pair[0]} alone, found {names}")
    return names


_IMPORT = re.compile(r"^import\s+(\S+)\s*$", re.MULTILINE)


def arm_scopes(arms_dir: Path) -> dict[str, str]:
    """scope module -> arm name, from `arms/<arm>.json` (fields `arm`, `scope`)."""
    scopes: dict[str, str] = {}
    for path in sorted(arms_dir.glob("*.json")):
        try:
            data: object = json.loads(path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as e:
            raise TaskError(f"{path}: {e}") from None
        arm = data.get("arm") if isinstance(data, dict) else None
        scope = data.get("scope") if isinstance(data, dict) else None
        if not isinstance(arm, str) or not isinstance(scope, str):
            raise TaskError(f"{path}: not an arm file (needs string fields arm, scope)")
        scopes[scope] = arm
    return scopes


def infer_arm(template_text: str, arms_dir: Path) -> str | None:
    """The arm whose scope module (`scope` of `arms_dir/<arm>.json`) the
    template imports; `None` when it imports none.  Importing two is an error."""
    scopes = arm_scopes(arms_dir)
    found = sorted({scopes[m] for m in _IMPORT.findall(template_text) if m in scopes})
    if len(found) > 1:
        raise TaskError(f"the template imports the scopes of several arms: {found}")
    return found[0] if found else None


def _task_from_entry(root: Path, entry: dict[str, object], source: str) -> Task:
    try:
        family = str(entry["family"])
        arm = str(entry["arm"])
        bench = str(entry["bench"])
    except KeyError as e:
        raise TaskError(f"{source}: missing field {e}") from None
    template = root / str(entry.get("template", f"tasks/{family}/{arm}/{bench}.lean"))
    offered_raw = entry.get("offered", [f"{bench}_ok", f"{bench}_not_ok"])
    if not isinstance(offered_raw, list):
        raise TaskError(f"{source}: offered must be a list")
    offered = check_offered(bench, tuple(str(n) for n in offered_raw), source)
    program = entry.get("program_module")
    olean = entry.get("template_olean")
    return Task(
        family=family,
        bench=bench,
        arm=arm,
        template=template,
        offered=offered,
        program_module=None if program is None else str(program),
        template_olean=None if olean is None else root / str(olean),
    )


def load_manifest(root: Path) -> dict[str, Task]:
    """Every task of `tasks/manifest.jsonl`, by id `family/arm/bench`."""
    path = root / "tasks" / "manifest.jsonl"
    tasks: dict[str, Task] = {}
    if not path.exists():
        return tasks
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        try:
            entry = json.loads(line)
        except json.JSONDecodeError as e:
            raise TaskError(f"{path}:{n}: {e}") from None
        if not isinstance(entry, dict):
            raise TaskError(f"{path}:{n}: not an object")
        task = _task_from_entry(root, entry, f"{path}:{n}")
        if task.id in tasks:
            raise TaskError(f"{path}:{n}: duplicate task {task.id}")
        tasks[task.id] = task
    return tasks


def validate_template(task: Task) -> None:
    """The template has one ordered region, which declares every offered theorem."""
    text = task.template_text()
    start, end = marker_bounds(text, task.template)
    region = text[start:end]
    for name in task.offered:
        if not re.search(rf"^\s*theorem\s+{re.escape(name)}\b", region, re.MULTILINE):
            raise TaskError(f"{task.template}: offered theorem {name} not in the region")


def task_from_path(root: Path, path: Path) -> Task:
    """The task of a template given by path: its manifest entry when the
    manifest lists this very file, else arm = the scope it imports, family =
    the grandparent directory, bench = the stem."""
    text = path.read_text(encoding="utf-8")
    arm = infer_arm(text, root / "arms")
    if arm is None:
        known = ", ".join(sorted(arm_scopes(root / "arms"))) or f"none: no arm file in {root / 'arms'}"
        raise TaskError(f"{path} imports no arm scope (the `scope` of an arms/<arm>.json: {known})")
    family, bench = path.resolve().parent.parent.name, path.stem
    listed = load_manifest(root).get(task_id(family, arm, bench))
    if listed is not None and listed.template.resolve() == path.resolve():
        return listed
    start, end = marker_bounds(text, path)
    declared = [n for n in (f"{bench}_ok", f"{bench}_not_ok")
                if re.search(rf"^\s*theorem\s+{re.escape(n)}\b", text[start:end], re.MULTILINE)]
    entry: dict[str, object] = {"family": family, "arm": arm, "bench": bench, "template": str(path),
                                "offered": declared}
    return _task_from_entry(root, entry, str(path))


def load_task(root: Path, ident: str) -> Task:
    """A task by id (`family/arm/bench`, from the manifest) or by template path."""
    manifest = load_manifest(root)
    if ident in manifest:
        task = manifest[ident]
    else:
        path = Path(ident)
        if not path.is_absolute():
            path = (root / path) if (root / path).exists() else path.resolve()
        if not path.exists() or path.suffix != ".lean":
            raise TaskError(f"unknown task {ident!r} (not a family/arm/bench id of the manifest, "
                            "not a template path)")
        task = task_from_path(root, path)
    validate_template(task)
    return task


def select(root: Path, family: str | None = None, arm: str | None = None) -> list[Task]:
    """Manifest tasks of a family and arm, in manifest order."""
    return [
        t
        for t in load_manifest(root).values()
        if (family is None or t.family == family) and (arm is None or t.arm == arm)
    ]
