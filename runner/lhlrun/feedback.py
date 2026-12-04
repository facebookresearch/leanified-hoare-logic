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

"""What the model reads of the Lean messages of a check (PROTOCOL §10.5).

Presentation only: nothing here reaches a verdict. ``grade.classify``
decides from ``lhl-check``'s JSON and the raw ``elab.json`` messages; this
module only shapes the text ``CheckResult.feedback()`` returns and the
final grade's diagnostic excerpt.

``render(messages)``:

1. **Noise.** Linter warnings (Lean's ``linter.*`` kinds: unused simp
   arguments, unused variables, unnecessary ``simpa``, ...) and deprecation
   warnings are dropped and counted. When there are errors, the errors come
   first, then the info messages (``#check``, ``#eval``, ...), and the
   remaining warnings are only counted.
2. **Cascades.** Consecutive messages at one position whose texts differ
   only in backquoted names (``Alternative `x` has not been provided``,
   37 times) become one line naming the others; a long message repeated
   verbatim at another position is replaced by a pointer to the first one.
3. **Goals.** Each message is cut to ``MESSAGE_CHARS`` without losing a
   goal's ``⊢`` line: hypotheses longer than ``HYP_CHARS`` keep their head
   (the ``hentry : IsEntryState {…whole program…}`` of vcgen), a long
   hypothesis repeated in a later goal is abbreviated, then, only while
   the message is still too long: hypotheses longer than
   ``HYP_CHARS_TIGHT`` keep their head, hypotheses are dropped from the top
   of each goal (the last ``KEEP_LAST_HYPS`` stay), long ``⊢`` items keep
   head and tail, every goal is reduced to its ``case`` line and ``⊢``,
   and trailing goals go. Every cut leaves a marker ``⟨… …⟩`` saying what
   was dropped. ``precut`` applies the same cut with a larger limit to
   what is stored (cache, records).
4. **Budget.** At most ``budget`` characters in all: the messages that do
   not fit are counted on a last line.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import Final

#: One message, after cutting.
MESSAGE_CHARS: Final = 6000
#: A hypothesis longer than this always keeps only its head.
HYP_CHARS: Final = 1000
#: When a message is too long, hypotheses longer than this keep their head.
HYP_CHARS_TIGHT: Final = 300
#: The head kept of an abbreviated hypothesis.
HYP_HEAD: Final = 160
#: A ``⊢`` item longer than this keeps head and tail when the message is too long.
GOAL_CHARS: Final = 2500
#: Hypotheses always kept at the bottom of a goal (the most recent).
KEEP_LAST_HYPS: Final = 3
#: A message at least this long, repeated verbatim, is shown once.
REPEAT_CHARS: Final = 200
#: Default budget of a whole rendering.
BUDGET_CHARS: Final = 40_000
#: What ``precut`` keeps of one message.
STORED_CHARS: Final = 20_000

_HEAD = re.compile(r"^(\d+:\d+): (error|warning|info|information): ", re.DOTALL)
_HYP = re.compile(r"^[^\s:⊢][^:\n]*? :(\s|$)")
_TICKS = re.compile(r"`[^`\n]*`")
_LINT_NOTE = "Note: This linter can be disabled with `set_option linter."
_DEPRECATED = re.compile(r"^`[^`]+` has been deprecated")


@dataclass(frozen=True)
class Msg:
    """One Lean message: ``pos`` is ``line:col`` (or empty)."""

    pos: str
    severity: str
    data: str
    kind: str = ""

    def line(self) -> str:
        head = ": ".join(x for x in (self.pos, self.severity) if x)
        return f"{head}: {self.data}" if head else self.data


def parse(text: str, kind: str = "") -> Msg:
    """A message from its ``L:C: severity: data`` text (``grade._message_text``)."""
    match = _HEAD.match(text)
    if match is None:
        return Msg("", "", text, kind)
    severity = "info" if match.group(2) == "information" else match.group(2)
    return Msg(match.group(1), severity, text[match.end():], kind)


def is_noise(m: Msg) -> bool:
    """A linter or deprecation warning."""
    if m.severity != "warning":
        return False
    if m.kind.startswith("linter.") or m.kind == "Lean.deprecatedAttr":
        return True
    return _LINT_NOTE in m.data or _DEPRECATED.match(m.data) is not None


# ------------------------------------------------------------------ goals


def _plural(n: int, word: str, many: str | None = None) -> str:
    return f"{n} {word}" if n == 1 else f"{n} {many or word + 's'}"


def _items(block: str) -> list[str]:
    """The items of a block: a line not starting with whitespace, with its
    indented continuation lines."""
    items: list[str] = []
    for line in block.split("\n"):
        if items and line[:1] in (" ", "\t"):
            items[-1] += "\n" + line
        else:
            items.append(line)
    return items


def _is_hyp(item: str) -> bool:
    return not item.startswith(("⊢", "case ")) and _HYP.match(item) is not None


_HYPS_MARKER = re.compile(r"^⟨… (\d+) hypothes[ie]s elided⟩$")


def _hyp_count(items: Sequence[str]) -> int:
    """The hypotheses of a goal, counting those an earlier cut elided."""
    n = 0
    for i in items:
        m = _HYPS_MARKER.match(i)
        n += int(m.group(1)) if m else int(_is_hyp(i))
    return n


def _is_context(item: str) -> bool:
    """A hypothesis, or a fragment or marker left by a cut (``⟨…``)."""
    return item.startswith("⟨") or _is_hyp(item)


def _abbrev(item: str, head: int) -> str:
    """The first ``head`` characters of a long item, then a marker."""
    if len(item) <= head + 40:
        return item
    cut = item[:head].rstrip()
    return f"{cut} ⟨… {len(item) - len(cut)} characters elided⟩"


def _head_tail(text: str, limit: int) -> str:
    """At most about ``limit`` characters: a fifth from the head, the rest
    from the tail (where a goal's ``⊢`` is)."""
    if len(text) <= limit:
        return text
    head = limit // 5
    tail = limit - head
    return f"{text[:head]}\n⟨… {len(text) - head - tail} characters elided …⟩\n{text[-tail:]}"


@dataclass
class _Goal:
    """A block of a message; ``goal`` when it has a ``⊢`` item."""

    items: list[str]
    #: Hypotheses as printed by Lean, before any cut.
    hyps: int = 0

    @property
    def goal(self) -> bool:
        return any(i.startswith("⊢") for i in self.items)

    def text(self) -> str:
        return "\n".join(self.items)


def _size(blocks: Sequence[_Goal]) -> int:
    return sum(len(b.text()) for b in blocks) + 2 * max(len(blocks) - 1, 0)


def cut_message(data: str, limit: int = MESSAGE_CHARS) -> str:
    """``data`` within about ``limit`` characters, keeping every ``⊢`` line it
    can (module docstring, step 3)."""
    blocks = [_Goal(items, _hyp_count(items)) for items in (_items(b) for b in data.split("\n\n"))]
    seen: set[str] = set()
    for b in blocks:  # always: huge hypotheses, and long ones already shown
        if not b.goal:
            continue
        for i, item in enumerate(b.items):
            if not _is_context(item):
                continue
            if len(item) > HYP_CHARS:
                b.items[i] = _abbrev(item, HYP_HEAD)
            elif _is_hyp(item) and len(item) > 120 and item in seen:
                name = item.split(" :", 1)[0]
                b.items[i] = f"{name} : ⟨… as in the goal above⟩"
            seen.add(item)
    if _size(blocks) > limit:  # long hypotheses
        for b in blocks:
            if b.goal:
                b.items = [_abbrev(i, HYP_HEAD) if _is_hyp(i) and len(i) > HYP_CHARS_TIGHT else i
                           for i in b.items]
    if _size(blocks) > limit:  # hypotheses from the top of each goal
        for b in blocks:
            if not b.goal:
                continue
            hyps = [k for k, i in enumerate(b.items) if _is_hyp(i)]
            drop = hyps[:-KEEP_LAST_HYPS] if len(hyps) > KEEP_LAST_HYPS else []
            if drop:
                marker = f"⟨… {_plural(len(drop), 'hypothesis', 'hypotheses')} elided⟩"
                kept = [i for k, i in enumerate(b.items) if k not in set(drop[1:])]
                kept[drop[0]] = marker
                b.items = kept
    if _size(blocks) > limit:  # long goals: head and tail
        for b in blocks:
            b.items = [_head_tail(i, GOAL_CHARS) if i.startswith("⊢") else i for i in b.items]
    goals = [b for b in blocks if b.goal]
    for b in goals[1:] + goals[:1]:  # each goal but the first, then the first: header, case, ⊢
        if _size(blocks) <= limit:
            break
        marker = [f"⟨… {_plural(b.hyps, 'hypothesis', 'hypotheses')} elided⟩"] if b.hyps else []
        first = next(k for k, i in enumerate(b.items) if _is_context(i) or i.startswith("⊢"))
        b.items = b.items[:first] + marker + [i for i in b.items if i.startswith("⊢")]
    if _size(blocks) > limit:  # trailing goals
        kept_blocks: list[_Goal] = []
        for k, b in enumerate(blocks):
            if kept_blocks and _size([*kept_blocks, b]) > limit - 300:
                rest = blocks[k:]
                cases = [i for r in rest for i in r.items[:1] if i.startswith("case ")]
                note = f"⟨… {len(rest)} more goals elided" + (f": {', '.join(cases)}" if cases else "") + "⟩"
                kept_blocks.append(_Goal([_abbrev(note, 400)]))
                break
            kept_blocks.append(b)
        blocks = kept_blocks
    return _head_tail("\n\n".join(b.text() for b in blocks), limit)


def precut(text: str) -> str:
    """An ``L:C: severity: data`` message with its data cut to
    ``STORED_CHARS`` the way ``cut_message`` does: what is stored."""
    if len(text) <= STORED_CHARS:
        return text
    m = parse(text)
    return Msg(m.pos, m.severity, cut_message(m.data, STORED_CHARS)).line()


# --------------------------------------------------------------- cascades


def _shape(data: str) -> str | None:
    """A one-line message with its backquoted names blanked, or ``None``."""
    if "\n" in data or "`" not in data:
        return None
    return _TICKS.sub("`_`", data)


def collapse(msgs: Sequence[Msg]) -> list[str]:
    """Render ``msgs`` as lines, collapsing cascades (module docstring, step 2)."""
    out: list[str] = []
    first_at: dict[str, str] = {}
    k = 0
    while k < len(msgs):
        m = msgs[k]
        shape = _shape(m.data)
        j = k + 1
        if shape is not None:
            while j < len(msgs) and (msgs[j].pos, msgs[j].severity) == (m.pos, m.severity) \
                    and _shape(msgs[j].data) == shape:
                j += 1
        if j - k > 1:
            others = [" ".join(_TICKS.findall(x.data)) for x in msgs[k + 1 : j]]
            listed = _abbrev(", ".join(others), 600)
            out.append(f"{m.line()} [and {j - k - 1} more like it here: {listed}]")
            k = j
            continue
        if m.data == "":
            out.append(m.line())
        else:
            data = cut_message(m.data)
            key = f"{m.severity}\0{data}"
            if len(data) >= REPEAT_CHARS and key in first_at:
                out.append(f"{m.pos}: {m.severity}: ⟨the same message as at {first_at[key]}⟩")
            else:
                if m.pos:
                    first_at.setdefault(key, m.pos)
                out.append(Msg(m.pos, m.severity, data, m.kind).line())
        k += 1
    return out


# ----------------------------------------------------------------- render


def render(msgs: Sequence[Msg], budget: int = BUDGET_CHARS) -> list[str]:
    """The lines the model reads for ``msgs`` (module docstring)."""
    noise = [m for m in msgs if is_noise(m)]
    rest = [m for m in msgs if not is_noise(m)]
    errors = [m for m in rest if m.severity == "error"]
    summary: list[str] = []
    if errors:
        infos = [m for m in rest if m.severity not in ("error", "warning")]
        warnings = [m for m in rest if m.severity == "warning"]
        shown = errors + infos
        hidden = len(warnings) + len(noise)
        if hidden:
            summary.append(f"⟨{_plural(hidden, 'warning')} not shown while there are errors⟩")
    else:
        shown = rest
        if noise:
            summary.append(f"⟨{_plural(len(noise), 'linter or deprecation warning')} not shown⟩")
    lines = collapse(shown)
    out: list[str] = []
    used = sum(len(s) + 1 for s in summary)
    for n, line in enumerate(lines):
        if used + len(line) + 1 > budget and out:
            summary.insert(0, f"⟨… {_plural(len(lines) - n, 'more message')} not shown⟩")
            break
        out.append(line)
        used += len(line) + 1
    return out + summary


def render_texts(texts: Iterable[str], kinds: Sequence[str] = (), budget: int = BUDGET_CHARS) -> list[str]:
    """``render`` on ``L:C: severity: data`` strings, with their kinds if known."""
    texts = list(texts)
    kinds = list(kinds) if len(kinds) == len(texts) else [""] * len(texts)
    return render([parse(t, k) for t, k in zip(texts, kinds, strict=True)], budget)


# ------------------------------------------------------- outside the markers


def outside_marker_edit(template: str, file_text: str) -> int | None:
    """The first line of ``file_text`` (1-based) where it differs from the
    template outside the task markers, or ``None``. Trailing whitespace and
    trailing blank lines are ignored; the region is not compared."""
    from lhlrun.tasks import END_MARKER, START_MARKER

    def parts(text: str) -> tuple[list[str], list[str], int] | None:
        lines = [ln.rstrip() for ln in text.split("\n")]
        while lines and not lines[-1]:
            lines.pop()
        starts = [k for k, ln in enumerate(lines) if ln.strip() == START_MARKER]
        ends = [k for k, ln in enumerate(lines) if ln.strip() == END_MARKER]
        if len(starts) != 1 or len(ends) != 1 or starts[0] > ends[0]:
            return None
        return lines[: starts[0] + 1], lines[ends[0] :], ends[0]

    mine, theirs = parts(file_text), parts(template)
    if mine is None or theirs is None:
        return None
    for (a, b, offset) in ((mine[0], theirs[0], 0), (mine[1], theirs[1], mine[2])):
        for k in range(max(len(a), len(b))):
            if k >= len(a) or k >= len(b) or a[k] != b[k]:
                return offset + min(k, max(len(a) - 1, 0)) + 1
    return None


def outside_marker_note(template: str, file_text: str) -> str | None:
    """The warning ``check`` adds when ``outside_marker_edit`` finds a change."""
    line = outside_marker_edit(template, file_text)
    if line is None:
        return None
    return (f"warning: Task.lean differs from the task outside the markers (first at line {line}); "
            "only the text between the markers is graded, so edits outside them are ignored")


# ----------------------------------------------------------------- timeouts


@dataclass(frozen=True)
class Progress:
    """What ``lhl-elab --progress`` left: the messages of the finished
    commands, in emission order, and the command running when it stopped."""

    messages: list[dict[str, object]]
    running_line: int | None
    running_text: str


def read_progress(text: str) -> Progress:
    """Parse a progress file; bad lines (a cut last line) are skipped."""
    import json

    messages: list[dict[str, object]] = []
    running: tuple[int | None, str] = (None, "")
    for raw in text.splitlines():
        try:
            entry = json.loads(raw)
        except ValueError:
            continue
        if not isinstance(entry, dict):
            continue
        if "start" in entry:
            line = entry.get("start")
            running = (line if isinstance(line, int) else None, str(entry.get("text", "")))
        elif "done" in entry:
            running = (None, "")
            got = entry.get("messages")
            if isinstance(got, list):
                messages += [m for m in got if isinstance(m, dict)]
    return Progress(messages, running[0], running[1])


def stopped_note(progress: Progress, why: str, seconds: float | None) -> str:
    """One line: where elaboration was when it was stopped."""
    after = f" after {seconds:.0f} s" if seconds is not None else ""
    if progress.running_line is None:
        return f"Lean was stopped ({why}{after}) between commands."
    return (f"Lean was stopped ({why}{after}) while elaborating the command at line "
            f"{progress.running_line}: {progress.running_text}; the messages of the "
            "commands before it follow.")
