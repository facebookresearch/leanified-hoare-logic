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

"""lhlrun.prompts: arm blocks from docs/arms, assembly, version, markers."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from lhlrun import prompts
from tests.harness_fixtures import SOURCES, TEMPLATE, make_root

FILES = {"LHL/Bench/Toy.lean": SOURCES["LHL/Bench/Toy.lean"], "LHL/Core.lean": "core"}


class ArmBlockTest(unittest.TestCase):
    def test_opsem_block_from_the_real_doc(self) -> None:
        block = prompts.arm_block("opsem")
        self.assertTrue(block.text.startswith("Your build has the language"))
        self.assertIn("interpreter `run`", block.text)
        # opsem is the baseline without help: no proof patterns (decision 13).
        self.assertNotIn("Proof patterns", block.text)
        self.assertNotIn("**Loops", block.text)
        hoare = prompts.arm_block("hoare")
        self.assertIn("Proof patterns (guidance, not lemmas):", hoare.text)
        # The blockquote's `>` prefixes are gone; nothing after the patterns leaks in.
        self.assertNotIn("\n>", block.text)
        self.assertNotIn("Compared with Leanified", block.text)

    def test_every_arm_has_a_block(self) -> None:
        arms = sorted(p.stem for p in (prompts.ARMS_DIR.parents[1] / "arms").glob("*.json"))
        self.assertIn("opsem", arms)
        for arm in arms:
            with self.subTest(arm=arm):
                text = prompts.arm_block(arm).text
                # opsem and conc-opsem: no proof patterns (decision 13); the others have them
                (self.assertNotIn if arm in ("opsem", "conc-opsem") else self.assertIn)("Proof patterns", text)

    def test_missing_arm_is_an_error(self) -> None:
        with self.assertRaises(prompts.PromptError):
            prompts.arm_block("no-such-arm")
        with self.assertRaises(prompts.PromptError):
            prompts.arm_block("../PLAN")

    def test_missing_sections_are_errors(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            arms = Path(tmp)
            (arms / "a.md").write_text("# A\n\n## Proof patterns\n\n1. x\n")
            (arms / "b.md").write_text("# B\n\n## What the model is told\n\n> hi\n")
            (arms / "c.md").write_text(
                "## What the model is told\n\nno quote\n\n## Proof patterns\n\n1. x\n"
            )
            (arms / "d.md").write_text(
                "## What the model is told (draft)\n\n> Told.\n> More.\n\n"
                "Commentary.\n\n## Proof patterns\n\n1. one\n\n## Other\n\nskip\n"
            )
            for arm in ("a", "b", "c"):
                with self.subTest(arm=arm), self.assertRaises(prompts.PromptError):
                    prompts.arm_block(arm, arms)
            block = prompts.arm_block("d", arms)
            self.assertEqual(block.text, "Told.\nMore.\n\nProof patterns:\n\n1. one")


class BuildTest(unittest.TestCase):
    def test_system_is_task_independent_and_versioned(self) -> None:
        one = prompts.build(TEMPLATE, FILES, "opsem", "harness", 25)
        other = prompts.build("x", {}, "opsem", "harness", 25)
        self.assertEqual(one.system, other.system)
        self.assertEqual(one.sha256, other.sha256)
        self.assertNotEqual(one.user, other.user)
        self.assertTrue(one.version.startswith("opsem/harness@k25:"))
        self.assertEqual(one.version.split(":")[1], one.sha256[:12])

    def test_modes_differ(self) -> None:
        k25 = prompts.build(TEMPLATE, FILES, "opsem", "harness", 25)
        k0 = prompts.build(TEMPLATE, FILES, "opsem", "harness", 0)
        shot = prompts.build(TEMPLATE, FILES, "opsem", "oneshot")
        nobash = prompts.build(TEMPLATE, FILES, "opsem", "harness", 25, bash=False)
        self.assertEqual(len({k25.sha256, k0.sha256, shot.sha256, nobash.sha256}), 4)
        self.assertIn("You have 25 checks", k25.system)
        self.assertIn("You cannot run Lean", k0.system)
        self.assertNotIn("`check`", k0.system)
        self.assertIn("```lean code block", shot.system)
        self.assertNotIn("`bash`", nobash.system)
        self.assertEqual(shot.version.split(":")[0], "opsem/oneshot")
        # The agent conditions share one user message; one-shot inlines the sources.
        self.assertEqual(k25.user, k0.user)
        self.assertIn("```lean\ncore\n```", shot.user)
        self.assertNotIn("```lean\ncore\n```", k25.user)
        self.assertIn("- `LHL/Core.lean`\n", k25.user)

    def test_user_message_carries_template_and_sources(self) -> None:
        user = prompts.build(TEMPLATE, FILES, "opsem", "oneshot").user
        self.assertTrue(user.startswith("`Task.lean`:"))
        self.assertIn(TEMPLATE.rstrip(), user)
        self.assertIn("`LHL/Bench/Toy.lean` (reference copy)", user)
        # Sorted by path: Bench before Core.
        self.assertLess(user.index("LHL/Bench/Toy.lean"), user.index("LHL/Core.lean"))


class DescribeTest(unittest.TestCase):
    def test_first_sentence_of_the_leading_comment(self) -> None:
        text = (
            "/-\n  The refutation half.  More text\n  here.\n\n  Second paragraph.\n-/\nimport X\n"
        )
        self.assertEqual(prompts.describe(text), "The refutation half.")
        self.assertEqual(prompts.describe("/-! Module doc -/"), "Module doc")
        self.assertEqual(prompts.describe("import X\n/- late -/"), "")
        # a licence tag, as a line comment or a first paragraph, is skipped
        self.assertEqual(prompts.describe("-- SPDX-License-Identifier: MIT\n/-\n  The table. More.\n-/"), "The table.")
        self.assertEqual(prompts.describe("/-\n  SPDX-License-Identifier: MIT\n\n  lwIP. More.\n-/"), "lwIP.")
        self.assertTrue(prompts.describe("/- " + "x" * 300 + " -/").endswith("…"))

    def test_real_sources(self) -> None:
        root = prompts.ARMS_DIR.parents[1]
        core = (root / "LHL" / "Core.lean").read_text(encoding="utf-8")
        self.assertTrue(prompts.describe(core).startswith("LHL core: TRUSTED"))


class TaskSourcesTest(unittest.TestCase):
    def test_import_closure_inside_the_library(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root, _ = make_root(Path(tmp))
            sources = prompts.task_sources(root, TEMPLATE)
        self.assertEqual(
            sorted(sources),
            ["LHL/Bench/Toy.lean", "LHL/Core.lean", "LHL/Interp/Sound.lean", "LHL/Opsem.lean"],
        )
        self.assertEqual(sources["LHL/Core.lean"], SOURCES["LHL/Core.lean"])

    def test_concurrent_library_sources(self) -> None:
        """`LHLConc` modules are read from `concurrency/` (its `srcDir`)."""
        root = prompts.ARMS_DIR.parents[1]
        sources = prompts.task_sources(root, "import LHLConc.Scope.Opsem\n")
        self.assertEqual(
            sorted(sources),
            ["LHL/Core.lean", "LHL/Interp/Sound.lean", "LHL/Lib/Data.lean", "LHL/Notation.lean",
             "LHL/Opsem/Scope.lean", "concurrency/LHLConc/Notation.lean",
             "concurrency/LHLConc/Scope/Opsem.lean", "concurrency/LHLConc/Semantics.lean",
             "concurrency/LHLConc/Syntax.lean"],
        )
        self.assertIsNone(prompts.module_relpath("Lean.Elab"))
        self.assertIsNone(prompts.module_relpath("LHLConc"))

    def test_real_opsem_closure(self) -> None:
        root = prompts.ARMS_DIR.parents[1]
        sources = prompts.task_sources(root, "import LHL.Opsem.Scope\n")
        self.assertEqual(
            sorted(sources),
            ["LHL/Core.lean", "LHL/Interp/Sound.lean", "LHL/Lib/Data.lean", "LHL/Notation.lean",
             "LHL/Opsem/Scope.lean"],
        )



class WorkspaceExamplesTest(unittest.TestCase):
    def test_section_parsed_not_prompted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            arms = repo / "docs" / "arms"
            arms.mkdir(parents=True)
            (arms / "a.md").write_text(
                "## What the model is told\n\n> Told.\n\n## Proof patterns\n\n1. one\n\n"
                "## Workspace examples\n\nProse.\n\n- `LHL/A/Ex.lean`\n- `LHL/A/Ex2.lean`: why\n\n## Next\n- `no.lean`\n"
            )
            (arms / "b.md").write_text("## What the model is told\n\n> Told.\n\n## Proof patterns\n\n1. one\n")
            self.assertEqual(prompts.arm_examples("a", arms), ["LHL/A/Ex.lean", "LHL/A/Ex2.lean"])
            self.assertEqual(prompts.arm_examples("b", arms), [])
            self.assertNotIn("Ex.lean", prompts.arm_block("a", arms).text)
            self.assertEqual(prompts.examples_root(arms), repo.resolve())
            (repo / "LHL" / "A").mkdir(parents=True)
            (repo / "LHL" / "A" / "Ex.lean").write_text("/- Shows A. -/\nimport LHL.Core\nimport LHL.Extra\n")
            (repo / "LHL" / "Core.lean").write_text("core")
            (repo / "LHL" / "Extra.lean").write_text("/- Extra. -/\n")
            got = prompts.example_sources(repo, ["LHL/A/Ex.lean"], {"LHL/Core.lean": "core"})
            self.assertEqual(sorted(got), ["LHL/A/Ex.lean", "LHL/Extra.lean"])
            for bad in (["LHL/A/Ex2.lean"], ["../x.lean"]):
                with self.subTest(bad=bad), self.assertRaises(prompts.PromptError):
                    prompts.example_sources(repo, bad, {})
            user = prompts.user_message(TEMPLATE, FILES, inline=False, examples=got)
            self.assertIn("Worked example of the method, in the working directory (not imported by "
                          "`Task.lean`; use `read`):\n- `LHL/A/Ex.lean`: Shows A.\n- `LHL/Extra.lean`: Extra.", user)
            self.assertNotIn("Worked example", prompts.user_message(TEMPLATE, FILES, inline=True, examples=got))

    def test_real_opsem_example_imports_only_the_scope(self) -> None:
        root = prompts.examples_root()
        paths = prompts.arm_examples("opsem")
        have = prompts.task_sources(root, "import LHL.Opsem.Scope\n")
        self.assertEqual(sorted(prompts.example_sources(root, paths, have)), paths)

    def test_shared_rules_name_theorem_not_lemma(self) -> None:
        self.assertIn("`theorem`,\n  not `lemma`", prompts.SHARED)
        self.assertNotIn("docs/arms", prompts.arm_block("opsem").text)


if __name__ == "__main__":
    unittest.main()
