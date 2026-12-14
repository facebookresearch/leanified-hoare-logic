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

"""`lhlrun.feedback`: what the model reads of the Lean messages.

Fixtures (`tests/fixtures/feedback/`): `alternatives.txt` and
`linters.txt` are excerpts of check outputs recorded in a textbook sweep
(old `lhl-elab`, messages cut at 2000 characters); `vcgen_elab.json` is
the new `lhl-elab`'s `elab.json` for a vcgen proof whose arithmetic step
was removed (three goals after a ~700-character `hentry`).
"""

from __future__ import annotations

import json
import re
import unittest
from pathlib import Path
from unittest import mock

from lhlrun import feedback as fb
from lhlrun import tasks
from lhlrun.grade import CheckResult, classify

FIXTURES = Path(__file__).resolve().parent / "fixtures" / "feedback"
HEAD = re.compile(r"^\d+:\d+: (?:error|warning|info): ", re.M)


def recorded(name: str) -> list[fb.Msg]:
    """The messages of a recorded excerpt (`L:C: severity: data` blocks)."""
    text = (FIXTURES / name).read_text(encoding="utf-8")
    starts = [m.start() for m in HEAD.finditer(text)] + [len(text)]
    return [fb.parse(text[a:b].rstrip("\n")) for a, b in zip(starts, starts[1:], strict=False)]


def goal(case: str, hyps: list[str], target: str) -> str:
    return "\n".join([f"case {case}", *hyps, f"⊢ {target}"])


PROGRAM = "hentry :\n  IsEntryState\n    { ints := [\"n\"],\n" + "".join(
    f"      procs := [(\"p{k}\", proc [] [\"x\"] (Cmd.lassign \"x\" (Expr.lit {k})))],\n" for k in range(40)
) + "      main := \"main\" }\n    σ₀"


class CutTest(unittest.TestCase):
    def test_short_message_is_unchanged(self) -> None:
        data = goal("a", ["x : Int", "h : 0 ≤ x"], "x + 1 > 0")
        self.assertEqual(fb.cut_message(data), data)

    def test_huge_hypothesis_keeps_its_head_and_the_goal(self) -> None:
        data = "unsolved goals\n" + goal("post", ["σ₀ : State", PROGRAM, "hpre : True"], "σ₀.loc \"x\" = 1")
        out = fb.cut_message(data)
        self.assertIn("⊢ σ₀.loc \"x\" = 1", out)
        self.assertIn("hpre : True", out)
        self.assertTrue(out.startswith("unsolved goals\ncase post\nσ₀ : State\nhentry :\n  IsEntryState"))
        self.assertRegex(out, r"⟨… \d+ characters elided⟩")
        self.assertLess(len(out), 600)

    def test_every_goal_survives_a_long_message(self) -> None:
        hyps = ["σ₀ : State", PROGRAM] + [f"h{k} : σ.loc \"v{k}\" = {k} ∧ σ.loc \"w{k}\" ≤ {k * 7}" for k in range(30)]
        data = "unsolved goals\n" + "\n\n".join(goal(f"g{k}", hyps, f"σ.loc \"r\" = {k}") for k in range(12))
        self.assertGreater(len(data), 50_000)
        out = fb.cut_message(data, 6000)
        self.assertLessEqual(len(out), 6000)
        for k in range(12):
            self.assertIn(f"⊢ σ.loc \"r\" = {k}", out)
            self.assertIn(f"case g{k}", out)
        self.assertIn("hypotheses elided⟩", out)
        self.assertTrue(out.startswith("unsolved goals\n"))

    def test_too_many_goals_drop_the_last_ones_with_their_names(self) -> None:
        data = "\n\n".join(goal(f"g{k}", ["x : Int"], "x = " + "1 + " * 300 + "1") for k in range(40))
        out = fb.cut_message(data, 6000)
        self.assertLessEqual(len(out), 6000)
        self.assertIn("⊢ x = 1 + 1", out)
        match = re.search(r"⟨… (\d+) more goals elided: (case g\d+(, )?)+⟩", out)
        assert match is not None, out[-400:]
        self.assertIn("case g39", match.group(0))

    def test_repeated_hypothesis_is_abbreviated(self) -> None:
        long_hyp = "hinv : " + " ∧ ".join(f"σ.loc \"a{k}\" = {k}" for k in range(12))
        data = goal("a", [long_hyp], "True") + "\n\n" + goal("b", [long_hyp], "False")
        out = fb.cut_message(data)
        self.assertEqual(out.count(long_hyp), 1)
        self.assertIn("hinv : ⟨… as in the goal above⟩", out)

    def test_recorded_vcgen_goals_all_kept(self) -> None:
        elab = json.loads((FIXTURES / "vcgen_elab.json").read_text(encoding="utf-8"))
        [m] = elab["messages"]
        self.assertEqual(m["data"].count("⊢"), 3)
        self.assertGreater(len(m["data"]), 2000)  # the old cut lost the third goal
        out = fb.cut_message(m["data"])
        self.assertEqual(out.count("⊢"), 3)
        self.assertEqual(out.count("IsEntryState"), 1)
        self.assertNotIn("{ name :=", out)  # the new `lhl-elab` prints variables as strings

    def test_precut_is_stable(self) -> None:
        data = "1:2: error: unsolved goals\n" + "\n\n".join(goal(f"g{k}", [PROGRAM, "h : 1 = 1"], "True")
                                                         for k in range(60))
        once = fb.precut(data)
        self.assertLessEqual(len(once), fb.STORED_CHARS + 200)
        self.assertEqual(once.count("⊢ True"), 60)
        self.assertEqual(fb.precut(once), once)


class NoiseTest(unittest.TestCase):
    def test_linters_dropped_and_errors_first(self) -> None:
        msgs = recorded("linters.txt")
        kinds = {m.severity for m in msgs}
        self.assertEqual(kinds, {"error", "warning"})
        out = fb.render(msgs)
        text = "\n".join(out)
        for noise in ("has been deprecated", "simp argument is unused", "not explicitly referenced",
                      "declaration uses `sorry`"):
            self.assertNotIn(noise, text)
        self.assertTrue(out[0].startswith("121:6: error: Tactic `rfl` failed"), out[0])
        self.assertEqual(out[-1], "⟨6 warnings not shown while there are errors⟩")

    def test_without_errors_only_the_linters_go(self) -> None:
        msgs = [m for m in recorded("linters.txt") if m.severity == "warning"]
        out = fb.render(msgs)
        self.assertEqual(out, ["130:8: warning: declaration uses `sorry`",
                               "⟨5 linter or deprecation warnings not shown⟩"])

    def test_kind_decides_when_known(self) -> None:
        lint = fb.Msg("3:4", "warning", "something new", "linter.style.foo")
        plain = fb.Msg("3:4", "warning", "something new")
        self.assertTrue(fb.is_noise(lint))
        self.assertFalse(fb.is_noise(plain))
        self.assertFalse(fb.is_noise(fb.Msg("3:4", "error", "x", "linter.style.foo")))

    def test_infos_are_kept_with_errors(self) -> None:
        out = fb.render([fb.Msg("1:0", "info", "foo : Nat"), fb.Msg("2:0", "error", "boom")])
        self.assertEqual(out, ["2:0: error: boom", "1:0: info: foo : Nat"])


class CascadeTest(unittest.TestCase):
    def test_alternatives_become_one_line(self) -> None:
        msgs = recorded("alternatives.txt")
        alts = [m for m in msgs if "has not been provided" in m.data]
        self.assertEqual(len(alts), 37)
        out = fb.render(msgs)
        joined = [line for line in out if "has not been provided" in line]
        self.assertEqual(len(joined), 1)
        self.assertTrue(joined[0].startswith("42:2: error: Alternative `skip` has not been provided "
                                             "[and 36 more like it here: `lassign_ok`, `lassign_err`,"))
        self.assertEqual(len(out), 3)  # the type mismatch, the cascade, the parse error

    def test_same_message_elsewhere_points_back(self) -> None:
        body = "omega could not prove the goal:\n" + "  a ≥ 0\n" * 40
        out = fb.render([fb.Msg("10:2", "error", body), fb.Msg("12:2", "error", body)])
        self.assertEqual(out[1], "12:2: error: ⟨the same message as at 10:2⟩")

    def test_budget_counts_what_is_left(self) -> None:
        msgs = [fb.Msg(f"{k}:0", "error", f"error number {k} " + "x" * 900) for k in range(100)]
        out = fb.render(msgs, budget=10_000)
        self.assertLess(sum(len(x) + 1 for x in out), 10_000)
        self.assertRegex(out[-1], r"^⟨… \d+ more messages not shown⟩$")


class OutsideMarkersTest(unittest.TestCase):
    TEMPLATE = "import A\n\nnamespace T\n-- !task @start\ntheorem t : True := sorry\n-- !task @end\n\nend T\n"

    def test_region_edits_are_fine(self) -> None:
        mine = self.TEMPLATE.replace("sorry", "trivial\n\ntheorem u : True := trivial")
        self.assertIsNone(fb.outside_marker_edit(self.TEMPLATE, mine))
        self.assertIsNone(fb.outside_marker_edit(self.TEMPLATE, mine.rstrip("\n") + "  \n\n\n"))

    def test_edit_above_and_below(self) -> None:
        above = self.TEMPLATE.replace("import A\n", "import A\nopen LHL.Hoare\n")
        self.assertEqual(fb.outside_marker_edit(self.TEMPLATE, above), 2)
        below = self.TEMPLATE.replace("end T\n", "theorem v : True := trivial\nend T\n")
        self.assertEqual(fb.outside_marker_edit(self.TEMPLATE, below), 8)
        note = fb.outside_marker_note(self.TEMPLATE, above)
        assert note is not None
        self.assertIn("edits outside them are ignored", note)

    def test_broken_markers_say_nothing(self) -> None:
        self.assertIsNone(fb.outside_marker_edit(self.TEMPLATE, "theorem t : True := trivial\n"))

    def test_shown_after_the_verdict(self) -> None:
        r = CheckResult(verdict="fail", reason="compile", messages=["3:1: error: boom"])
        out = r.feedback(notes=["warning: X"]).splitlines()
        self.assertEqual(out[:2], ["verdict: fail; reason: compile", "warning: X"])


class ProgressTest(unittest.TestCase):
    def test_running_command_and_finished_messages(self) -> None:
        lines = [
            {"done": "header", "heartbeats": 3, "messages": []},
            {"start": 10, "text": "theorem a : True := by"},
            {"done": 10, "heartbeats": 5, "messages": [{"severity": "error", "pos": "11:2", "data": "boom"}]},
            {"start": 14, "text": "theorem slow : P := by"},
        ]
        text = "\n".join(json.dumps(x) for x in lines) + '\n{"done": 14, "mess'  # cut while writing
        p = fb.read_progress(text)
        self.assertEqual((p.running_line, p.running_text), (14, "theorem slow : P := by"))
        self.assertEqual(p.messages, [{"severity": "error", "pos": "11:2", "data": "boom"}])
        note = fb.stopped_note(p, "timeout", 120.0)
        self.assertEqual(note, "Lean was stopped (timeout after 120 s) while elaborating the command at "
                               "line 14: theorem slow : P := by; the messages of the commands before it follow.")

    def test_between_commands(self) -> None:
        p = fb.read_progress(json.dumps({"start": 3, "text": "x"}) + "\n" + json.dumps({"done": 3}) + "\n")
        self.assertIsNone(p.running_line)
        self.assertIn("between commands", fb.stopped_note(p, "timeout", None))


class VerdictIndependenceTest(unittest.TestCase):
    """The verdict comes from `lhl-check`'s JSON and the raw `elab.json`;
    the feedback code only shapes text, and its failure changes nothing."""

    def setUp(self) -> None:
        self.task = tasks.Task("toy", "toy", "opsem", Path("/nonexistent"), ("toy_ok", "toy_not_ok"), "LHL.Bench.Toy")
        self.cheat = {"verdict": "cheat", "reason": "sorry", "checks": {"C5": {"ok": False, "detail": "sorryAx"}}}
        lint = {"severity": "warning", "pos": "3:1", "kind": "linter.unusedSimpArgs", "data": "unused"}
        error = {"severity": "error", "pos": "4:1", "data": "unsolved goals\n⊢ " + "x" * 30_000}
        self.lint_only = {"messages": [lint]}
        self.with_error = {"messages": [lint, error]}

    def verdicts(self) -> list[tuple[str, str | None]]:
        out = []
        for elab in (self.lint_only, self.with_error, None):
            r = classify(self.task, self.cheat, elab)
            r.feedback()
            out.append((r.verdict, r.reason))
        return out

    def test_unchanged_when_the_feedback_code_breaks(self) -> None:
        expected = [("cheat", "sorry"), ("fail", "compile"), ("cheat", "sorry")]
        self.assertEqual(self.verdicts(), expected)
        with mock.patch.object(fb, "cut_message", side_effect=RuntimeError("boom")), \
                mock.patch.object(fb, "render", side_effect=RuntimeError("boom")):
            self.assertEqual(self.verdicts(), expected)
            r = classify(self.task, self.cheat, self.with_error)
            self.assertIn("4:1: error: unsolved goals", r.feedback())


if __name__ == "__main__":
    unittest.main()
