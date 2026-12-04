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

import tempfile
import unittest
from pathlib import Path

from lhlrun import tasks
from lhlrun.tasks import END_MARKER, START_MARKER, SpliceError, TaskError
from tests.fakes import TEMPLATE, make_install


class SpliceTest(unittest.TestCase):
    def test_whole_file_region_replaces_template_region(self) -> None:
        sub = f"import Evil\nset_option x 1\n{START_MARKER}\ntheorem toy_ok : True := trivial\n{END_MARKER}\n#exit\n"
        out = tasks.splice(TEMPLATE, sub)
        self.assertIn("theorem toy_ok : True := trivial", out)
        self.assertNotIn("import Evil", out)
        self.assertNotIn("#exit", out)
        self.assertNotIn("sorry", out)
        self.assertTrue(out.startswith("import LHL.Opsem\nimport LHL.Bench.Toy\n"))
        self.assertTrue(out.endswith(f"{END_MARKER}\n\nend LHL.Task\n"))
        self.assertEqual(out.count(START_MARKER), 1)

    def test_bare_region(self) -> None:
        out = tasks.splice(TEMPLATE, "theorem toy_ok : True := trivial")
        self.assertIn(f"{START_MARKER}\ntheorem toy_ok : True := trivial\n{END_MARKER}", out)

    def test_refusals(self) -> None:
        bad = [
            f"{START_MARKER}\nx\n",  # one marker
            f"{END_MARKER}\nx\n{START_MARKER}\n",  # out of order
            f"{START_MARKER}\n{START_MARKER}\nx\n{END_MARKER}\n",  # repeated
            f"x\n{END_MARKER}",  # end alone
        ]
        for sub in bad:
            with self.subTest(sub=sub), self.assertRaises(SpliceError):
                tasks.splice(TEMPLATE, sub)

    def test_template_must_have_one_region(self) -> None:
        with self.assertRaises(SpliceError):
            tasks.splice("import X\n", "theorem a : True := trivial")

    def test_offered(self) -> None:
        self.assertEqual(tasks.check_offered("b", ("b_ok", "b_not_ok"), "s"), ("b_ok", "b_not_ok"))
        self.assertEqual(tasks.check_offered("b", ("b_ok",), "s"), ("b_ok",))
        for names in [("b_not_ok",), ("b_ok", "c_ok"), ("b_ok", "b_not_ok", "b_x")]:
            with self.subTest(names=names), self.assertRaises(TaskError):
                tasks.check_offered("b", names, "s")

    def test_infer_arm(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            arms = make_install(Path(d)).root / "arms"
            self.assertEqual(tasks.infer_arm("import LHL.WP.WPHelpers\nimport LHL.Bench.X\n", arms), "wp")
            self.assertEqual(tasks.infer_arm("import LHL.Opsem\n", arms), "opsem")
            self.assertEqual(tasks.infer_arm("import LHL.Vcgen.VcgenHelpers\n", arms), "vcgen")
            self.assertEqual(tasks.infer_arm("import LHL.Hoare.HoareHelpers\nimport LHL.Bench.X\n", arms), "hoare")
            self.assertIsNone(tasks.infer_arm("import LHL.Bench.X\n", arms))
            # the scope comes from the arm file only: no naming convention
            self.assertIsNone(tasks.infer_arm("import LHL.Hoare.Scope\n", arms))
            (arms / "hoare.json").write_text('{"arm": "hoare", "scope": "LHL.Hoare.Scope"}')
            self.assertEqual(tasks.infer_arm("import LHL.Hoare.Scope\n", arms), "hoare")
            with self.assertRaises(TaskError):
                tasks.infer_arm("import LHL.WP.WPHelpers\nimport LHL.Vcgen.VcgenHelpers\n", arms)
            (arms / "bad.json").write_text('{"arm": "bad"}')
            with self.assertRaises(TaskError):
                tasks.infer_arm("import LHL.WP.WPHelpers\n", arms)


class LoadTest(unittest.TestCase):
    def test_manifest_and_path(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            inst = make_install(Path(d))
            t = tasks.load_task(inst.root, "toy/opsem/toy")
            self.assertEqual((t.family, t.bench, t.arm), ("toy", "toy", "opsem"))
            self.assertEqual(t.offered, ("toy_ok", "toy_not_ok"))
            self.assertEqual(t.full_name("not_ok"), "LHL.Task.toy_not_ok")
            t2 = tasks.load_task(inst.root, "tasks/toy/opsem/toy.lean")
            self.assertEqual(t2, t)
            self.assertEqual([x.id for x in tasks.select(inst.root, family="toy", arm="opsem")], ["toy/opsem/toy"])
            self.assertEqual(tasks.select(inst.root, arm="wp"), [])

    def test_template_outside_manifest_infers_arm(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            inst = make_install(Path(d))
            other = inst.root / "tasks" / "fam" / "wp" / "toy.lean"
            other.parent.mkdir(parents=True)
            other.write_text(TEMPLATE.replace("import LHL.Opsem\n", "import LHL.WP.WPHelpers\n"))
            t = tasks.load_task(inst.root, str(other))
            self.assertEqual((t.family, t.arm, t.bench, t.id), ("fam", "wp", "toy", "fam/wp/toy"))
            self.assertEqual(t.offered, ("toy_ok", "toy_not_ok"))

    def test_path_outside_tasks_dir(self) -> None:
        # the e2e layout: <family>/<arm>/<bench>.lean anywhere on disk
        with tempfile.TemporaryDirectory() as d:
            inst = make_install(Path(d))
            other = Path(d) / "e2e" / "vcgen" / "toy.lean"
            other.parent.mkdir(parents=True)
            other.write_text(TEMPLATE.replace("import LHL.Opsem\n", "import LHL.Vcgen.VcgenHelpers\n")
                             .replace("theorem toy_not_ok : ¬ Holds toySpec toy := by\n  sorry\n", ""))
            t = tasks.load_task(inst.root, str(other))
            self.assertEqual((t.family, t.arm, t.offered), ("e2e", "vcgen", ("toy_ok",)))

    def test_same_bench_in_two_arms(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            inst = make_install(Path(d))
            wp = inst.root / "tasks" / "toy" / "wp" / "toy.lean"
            wp.parent.mkdir(parents=True)
            wp.write_text(TEMPLATE.replace("import LHL.Opsem\n", "import LHL.WP.WPHelpers\n"))
            with open(inst.root / "tasks" / "manifest.jsonl", "a") as f:
                f.write('{"family": "toy", "arm": "wp", "bench": "toy"}\n')
            m = tasks.load_manifest(inst.root)
            self.assertEqual(sorted(m), ["toy/opsem/toy", "toy/wp/toy"])
            self.assertEqual(m["toy/wp/toy"].template, wp)
            self.assertEqual(tasks.load_task(inst.root, "tasks/toy/wp/toy.lean"), m["toy/wp/toy"])
            self.assertEqual([t.id for t in tasks.select(inst.root, arm="wp")], ["toy/wp/toy"])
            with self.assertRaises(TaskError):
                tasks.load_task(inst.root, "toy/toy")  # the old two-part id is not a task

    def test_template_without_scope_import(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            inst = make_install(Path(d))
            other = inst.root / "tasks" / "fam" / "opsem" / "toy.lean"
            other.parent.mkdir(parents=True)
            other.write_text(TEMPLATE.replace("import LHL.Opsem\n", ""))
            with self.assertRaises(TaskError):
                tasks.load_task(inst.root, str(other))

    def test_bad_manifest(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            inst = make_install(Path(d))
            m = inst.root / "tasks" / "manifest.jsonl"
            m.write_text(m.read_text() * 2)
            with self.assertRaises(TaskError):
                tasks.load_manifest(inst.root)
            m.write_text('{"family": "toy", "bench": "toy", "arm": "opsem", "offered": ["toy_not_ok"]}\n')
            with self.assertRaises(TaskError):
                tasks.load_manifest(inst.root)
            m.write_text('{"family": "toy", "bench": "toy"}\n')  # no arm
            with self.assertRaises(TaskError):
                tasks.load_manifest(inst.root)

    def test_template_missing_offered(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            inst = make_install(Path(d))
            (inst.root / "tasks" / "toy" / "opsem" / "toy.lean").write_text(TEMPLATE.replace("toy_not_ok", "other"))
            with self.assertRaises(TaskError):
                tasks.load_task(inst.root, "toy/opsem/toy")


if __name__ == "__main__":
    unittest.main()
