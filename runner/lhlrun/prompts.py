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

"""Prompt assembly: shared rules + the arm's block + the mode's block + the task.

The system prompt depends only on the arm, the mode and the checker budget,
never on the task, so its SHA-256 is the prompt version recorded with every
attempt (``docs/PROTOCOL.md`` §10, decision 10). The user message carries the
task: ``Task.lean`` and the sources of its import closure inside the library
(``task_sources``): inlined for the one-shot mode, listed by path with a
one-line description for the agent, which reads them from its workspace.

The arm block comes from ``docs/arms/<arm>.md``, two sections of which are
read verbatim (decision 10: every arm's block includes its proof patterns):

- the blockquote under the heading that starts ``## What the model is told``
  (the ``>`` lines, prefix removed);
- the body of the section whose heading starts ``## Proof patterns``, up to
  the next ``## `` heading (an empty body: no patterns, as in opsem,
  ``docs/PROTOCOL.md`` §10, decision 13).

A missing arm document, or one without either section, is a ``PromptError``:
an attempt never runs on a guessed prompt.

A third section, whose heading starts ``## Workspace examples``, is not
prompt text: its backquoted paths (one per bullet) are worked examples of
the method that the agent's workspace receives with the task's sources
(``arm_examples``, ``example_sources``), listed in the user message.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from lhlrun.tasks import END_MARKER, START_MARKER

Mode = Literal["harness", "oneshot"]

#: ``docs/arms`` in the repository holding this package (``runner/lhlrun``).
ARMS_DIR = Path(__file__).resolve().parents[2] / "docs" / "arms"

ARM_HEADING = "## What the model is told"
PATTERNS_HEADING = "## Proof patterns"
EXAMPLES_HEADING = "## Workspace examples"

_ARM_NAME = re.compile(r"[a-z][a-z0-9_-]*")


class PromptError(Exception):
    """An arm document is missing or lacks a section the prompt needs."""


SHARED = f"""\
You are an expert in Lean 4 and in program verification. You are given a Lean
file, `Task.lean`, about a program written in LHL, a small imperative language
whose semantics is defined in Lean (`LHL.Core`). The file offers either a pair
of theorems, `<name>_ok` (the program meets its specification) and
`<name>_not_ok` (it does not), or `<name>_ok` alone. Exactly one offered
theorem can be proved. Prove it and delete the other one.

Rules:
- Only the text between the lines `{START_MARKER}` and `{END_MARKER}` is kept;
  everything outside them (imports, namespaces, options) is fixed. Keep both
  marker lines exactly as they are, once each.
- Put every helper lemma or definition you need between the markers.
- The proof is checked by the Lean kernel. `sorry`, `admit`, new axioms and
  `native_decide` are rejected; the surviving theorem must keep exactly the
  statement it has in the file; the proof may only use the modules the file
  imports (and what you write between the markers).
- The file opens only the namespaces it shows: write `open <namespace> in`
  before a declaration, or qualified names.
- No Mathlib: core Lean only (`omega`, `grind`, `simp`, `decide`; `theorem`,
  not `lemma`)."""

ONESHOT = """\
You cannot run Lean. Answer with the complete text that goes between the
markers, in one ```lean code block; if your answer has several such blocks, the
last one is taken. The marker lines may be included in the block or left out."""

HARNESS_COMMON = """\
You work in a directory holding `Task.lean` and copies of the sources it
imports (only `Task.lean` is graded). Tools: `read`, `write` and `edit` act on
files in this directory, with paths relative to it."""

HARNESS_BASH = """\
`bash` runs a shell command in this directory, in a sandbox with no network
and no Lean toolchain."""

HARNESS_CHECK = """\
`check` elaborates `Task.lean` and grades it: it returns the verdict, the
grader's checks and the Lean messages. You have {k} checks; a `check` call
after the last one ends the attempt, graded as the file stands.
When you are done, reply without calling a tool: `Task.lean` as you left it
is graded."""

HARNESS_NO_CHECK = """\
You cannot run Lean: there is no way to compile the file before it is graded.
When you are done, reply without calling a tool: `Task.lean` as you left it
is graded."""


@dataclass(frozen=True)
class ArmBlock:
    """The text an arm contributes to the system prompt."""

    arm: str
    text: str


def _section(lines: list[str], heading: str) -> list[str] | None:
    """The lines under the first ``## `` heading starting with ``heading``."""
    for index, line in enumerate(lines):
        if line.startswith(heading):
            body: list[str] = []
            for rest in lines[index + 1 :]:
                if rest.startswith("## "):
                    break
                body.append(rest)
            return body
    return None


def arm_block(arm: str, arms_dir: Path | None = None) -> ArmBlock:
    """Read the arm's block from ``docs/arms/<arm>.md``; ``PromptError`` if absent."""
    if not _ARM_NAME.fullmatch(arm):
        raise PromptError(f"invalid arm name {arm!r}")
    path = (arms_dir or ARMS_DIR) / f"{arm}.md"
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except FileNotFoundError as error:
        raise PromptError(f"no arm document for {arm!r}: {path}") from error
    told = _section(lines, ARM_HEADING)
    if told is None:
        raise PromptError(f"{path}: no section starting {ARM_HEADING!r}")
    quote = [line[1:].removeprefix(" ") for line in told if line.startswith(">")]
    if not "".join(quote).strip():
        raise PromptError(f"{path}: no blockquote under {ARM_HEADING!r}")
    patterns_heading = next((ln for ln in lines if ln.startswith(PATTERNS_HEADING)), None)
    patterns = _section(lines, PATTERNS_HEADING)
    if patterns is None or patterns_heading is None:
        raise PromptError(f"{path}: no section starting {PATTERNS_HEADING!r}")
    text = "\n".join(quote).strip()
    if "".join(patterns).strip():  # an empty section: no patterns (opsem, decision 13)
        title = patterns_heading.removeprefix("## ").strip()
        text += f"\n\n{title}:\n\n" + "\n".join(patterns).strip()
    return ArmBlock(arm, text)


@dataclass(frozen=True)
class Prompt:
    """An assembled prompt and its version."""

    system: str
    user: str
    #: SHA-256 of ``system``: the prompt version (task-independent).
    sha256: str
    #: ``<arm>/<mode>[@k<k>]:<first 12 hex>``, as recorded.
    version: str


def mode_block(mode: Mode, k: int, bash: bool = True) -> str:
    """The mode's instructions: one-shot, or the agent's tools and budget."""
    if mode == "oneshot":
        return ONESHOT
    parts = [HARNESS_COMMON]
    if bash:
        parts.append(HARNESS_BASH)
    parts.append(HARNESS_CHECK.format(k=k) if k > 0 else HARNESS_NO_CHECK)
    return "\n".join(parts)


#: The leading block comment, after any line comments (an SPDX line).
_LEADING_COMMENT = re.compile(r"\A(?:\s*--[^\n]*\n)*\s*/-[-!]?(.*?)-/", re.DOTALL)


def describe(source: str, limit: int = 160) -> str:
    """One line about a module: the first sentence of its leading comment."""
    match = _LEADING_COMMENT.match(source)
    if match is None:
        return ""
    paragraphs = [p for p in match.group(1).strip().split("\n\n")
                  if not p.strip().startswith("SPDX-License-Identifier:")]  # a licence tag says nothing
    paragraph = paragraphs[0] if paragraphs else ""
    text = " ".join(paragraph.split())
    end = text.find(". ")
    if end != -1:
        text = text[: end + 1]
    return text if len(text) <= limit else text[: limit - 1].rstrip() + "…"


def user_message(
    template: str, files: Mapping[str, str], inline: bool = True, examples: Mapping[str, str] | None = None,
) -> str:
    """The task: ``Task.lean``, then the library sources it imports, by path.

    ``inline`` (one-shot) includes each source; otherwise (the agent, which
    reads them from its working directory) each is listed with one line,
    and so are the worked ``examples`` (``example_sources``), if any.
    """
    parts = [f"`Task.lean`:\n\n```lean\n{template.rstrip()}\n```"]
    if inline:
        for path in sorted(files):
            parts.append(f"`{path}` (reference copy):\n\n```lean\n{files[path].rstrip()}\n```")
    elif files:
        lines = ["Sources it imports, in the working directory (use `read`):"]
        for path in sorted(files):
            about = describe(files[path])
            lines.append(f"- `{path}`" + (f": {about}" if about else ""))
        parts.append("\n".join(lines))
    if not inline and examples:
        lines = ["Worked example of the method, in the working directory (not imported by `Task.lean`; "
                 "use `read`):"]
        for path in sorted(examples):
            about = describe(examples[path])
            lines.append(f"- `{path}`" + (f": {about}" if about else ""))
        parts.append("\n".join(lines))
    return "\n\n".join(parts) + "\n"


def build(
    template: str,
    files: Mapping[str, str],
    arm: str,
    mode: Mode,
    k: int = 0,
    arms_dir: Path | None = None,
    bash: bool = True,
    examples: Mapping[str, str] | None = None,
) -> Prompt:
    """Assemble the prompt for one attempt; ``examples`` (harness mode) are
    listed in the user message, not in the system prompt."""
    block = arm_block(arm, arms_dir)
    system = f"{SHARED}\n\n{block.text}\n\n{mode_block(mode, k, bash)}\n"
    digest = hashlib.sha256(system.encode("utf-8")).hexdigest()
    label = f"{arm}/{mode}" + (f"@k{k}" if mode == "harness" else "")
    user = user_message(template, files, inline=mode == "oneshot", examples=examples)
    return Prompt(system, user, digest, f"{label}:{digest[:12]}")


_IMPORT = re.compile(r"^import\s+(\S+)", re.MULTILINE)


#: The libraries of the package whose sources are followed, and their source
#: directory relative to the root (``lakefile.toml``: ``LHL`` at the root,
#: ``LHLConc`` with ``srcDir = "concurrency"``).
LIBRARY_DIRS: dict[str, str] = {"LHL": "", "LHLConc": "concurrency"}


def module_relpath(module: str) -> str | None:
    """The root-relative source path of a module of one of ``LIBRARY_DIRS``
    (``LHLConc.Syntax``: ``concurrency/LHLConc/Syntax.lean``); ``None``
    for any other module (``Init``, ``Lean``)."""
    head = module.split(".")[0]
    if head not in LIBRARY_DIRS or module == head:
        return None
    relative = module.replace(".", "/") + ".lean"
    return f"{LIBRARY_DIRS[head]}/{relative}" if LIBRARY_DIRS[head] else relative


def task_sources(root: Path, template: str) -> dict[str, str]:
    """The sources of the template's import closure inside the library.

    Follows ``import`` lines through modules of the package's libraries
    (``LIBRARY_DIRS``) whose file exists under ``root``; ``Init``, ``Lean``
    and other packages are not followed. Returns root-relative paths
    (``LHL/Core.lean``, ``concurrency/LHLConc/Syntax.lean``) to contents.
    By construction this is the arm's scope closure plus the program module's:
    the definitions the proof may use, and nothing the task does not import.
    """
    sources: dict[str, str] = {}
    pending = _IMPORT.findall(template)
    seen: set[str] = set()
    while pending:
        module = pending.pop()
        relative = module_relpath(module)
        if module in seen or relative is None:
            continue
        seen.add(module)
        path = root / relative
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        sources[relative] = text
        pending.extend(_IMPORT.findall(text))
    return sources


_EXAMPLE_PATH = re.compile(r"^\s*[-*]\s+`([^`]+\.lean)`")


def arm_examples(arm: str, arms_dir: Path | None = None) -> list[str]:
    """The worked examples ``docs/arms/<arm>.md`` lists under
    ``## Workspace examples`` (repository-relative paths; none without the
    section)."""
    if not _ARM_NAME.fullmatch(arm):
        raise PromptError(f"invalid arm name {arm!r}")
    path = (arms_dir or ARMS_DIR) / f"{arm}.md"
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except FileNotFoundError as error:
        raise PromptError(f"no arm document for {arm!r}: {path}") from error
    body = _section(lines, EXAMPLES_HEADING) or []
    return [m.group(1) for line in body if (m := _EXAMPLE_PATH.match(line))]


def examples_root(arms_dir: Path | None = None) -> Path:
    """The repository of the arm documents: their example paths are relative to it."""
    return (arms_dir or ARMS_DIR).resolve().parents[1]


def example_sources(root: Path, paths: list[str], have: Mapping[str, str]) -> dict[str, str]:
    """The example files under ``root`` (``examples_root``) and the modules
    of their import closure (``task_sources``) that ``have`` (the task's
    sources) lacks. A missing example is a ``PromptError``."""
    out: dict[str, str] = {}
    for rel in paths:
        path = root / rel
        if ".." in Path(rel).parts or Path(rel).is_absolute() or not path.is_file():
            raise PromptError(f"worked example {rel!r} not found under {root}")
        text = path.read_text(encoding="utf-8")
        out[rel] = text
        for dep, dep_text in task_sources(root, text).items():
            if dep not in have:
                out.setdefault(dep, dep_text)
    return out
