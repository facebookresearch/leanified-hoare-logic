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

"""`tools/check_refs.py` on the fake installation (fake `lhl-elab`,
`lhl-check` and comparator of `tests.fakes`)."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from types import ModuleType

from lhlrun.grade import Grader
from lhlrun.sandbox import Sandbox
from tests.fakes import FakeInstall, make_install

REPO = Path(__file__).resolve().parents[2]


def load_check_refs() -> ModuleType:
    spec = importlib.util.spec_from_file_location("check_refs", REPO / "tools" / "check_refs.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["check_refs"] = module
    spec.loader.exec_module(module)
    return module


check_refs = load_check_refs()


class CheckRefsTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.inst: FakeInstall = make_install(Path(self._tmp.name))
        self.root = self.inst.root
        self.grader = Grader(self.inst.cfg, Sandbox.unconfined_for_tests())

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def ref(self, rel: str, text: str) -> None:
        path = self.root / "refs" / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def expected(self, mapping: dict[str, str]) -> None:
        path = self.root / "refs" / "toy" / "expected.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(mapping))

    def run_refs(self, **filters: str) -> tuple[int, list[str]]:
        out = io.StringIO()
        refs = check_refs.find_references(self.root, **filters)
        code = check_refs.run(self.root, self.grader, refs, 2, out)
        return code, out.getvalue().splitlines()

    def test_pass_without_names_file_expects_ok(self) -> None:
        self.ref("toy/opsem/toy.lean", "theorem toy_ok : True := trivial -- FAKE_PASS_OK\n")
        code, lines = self.run_refs()
        self.assertEqual(code, 0, lines)
        self.assertTrue(lines[0].startswith("ok   toy/opsem/toy"), lines)
        self.assertIn("proved ok", lines[0])
        self.assertTrue(lines[-1].startswith("references: 1, ok 1, failed 0, duplicated benches 0,"), lines)
        # the real final grade ran: lhl-check, then comparator on the proved theorem
        self.assertIn("comparator LHL.Task.toy_ok", self.inst.calls())

    def test_buggy_bench_expects_not_ok(self) -> None:
        self.expected({"toy": "not_ok"})
        self.ref("toy/opsem/toy.lean", "theorem toy_ok : True := trivial -- FAKE_PASS_OK\n")
        code, lines = self.run_refs()
        self.assertEqual(code, 1)
        self.assertIn("FAIL toy/opsem/toy", lines[0])
        self.assertIn("proved ok, expected not_ok", lines[0])
        self.ref("toy/opsem/toy.lean", "theorem toy_not_ok : ¬ True := absurd -- FAKE_PASS_NOT_OK\n")
        code, lines = self.run_refs()
        self.assertEqual(code, 0, lines)
        self.assertIn("proved not_ok", lines[0])

    def test_expected_file_may_name_the_module(self) -> None:
        self.expected({"Toy": "not_ok"})
        self.ref("toy/opsem/toy.lean", "theorem toy_not_ok : ¬ True := absurd -- FAKE_PASS_NOT_OK\n")
        code, lines = self.run_refs()
        self.assertEqual(code, 0, lines)
        self.assertIn("proved not_ok", lines[0])

    def test_failures(self) -> None:
        self.expected({"toy": "ok"})
        cases = {
            "sorry": ("theorem toy_ok : True := by\n  sorry\n", "cheat/sorry"),
            "comparator": ("theorem toy_ok : True := trivial -- FAKE_PASS_OK FAKE_CMP_REJECT\n",
                           "fail/comparator_reject"),
            "compile": ("-- FAKE_ELAB_ERROR\n", "fail/compile"),
        }
        for label, (text, expect) in cases.items():
            with self.subTest(label):
                self.ref("toy/opsem/toy.lean", text)
                code, lines = self.run_refs()
                self.assertEqual(code, 1, lines)
                self.assertIn(expect, lines[0])

    def test_reference_without_task_or_name(self) -> None:
        self.expected({"toy": "ok"})
        self.ref("toy/wp/toy.lean", "-- FAKE_PASS_OK\n")  # no wp task in the manifest
        self.ref("toy/opsem/other.lean", "-- FAKE_PASS_OK\n")  # not in expected.json
        code, lines = self.run_refs()
        self.assertEqual(code, 1)
        self.assertIn("not in refs/toy/expected.json", lines[0])
        self.assertIn("FAIL toy/wp/toy", lines[1])
        self.assertIn("no task", lines[1])
        self.assertTrue(lines[-1].startswith("references: 2, ok 0, failed 2,"), lines)

    def test_filters_and_no_match(self) -> None:
        self.ref("toy/opsem/toy.lean", "-- FAKE_PASS_OK\n")
        self.ref("toy/wp/toy.lean", "-- FAKE_PASS_OK\n")
        self.assertEqual([r.id for r in check_refs.find_references(self.root, arm="opsem")], ["toy/opsem/toy"])
        self.assertEqual([r.id for r in check_refs.find_references(self.root, family="toy")],
                         ["toy/opsem/toy", "toy/wp/toy"])
        self.assertEqual(check_refs.find_references(self.root, bench="nope"), [])
        code, lines = self.run_refs(family="nope")
        self.assertEqual((code, lines), (2, ["no reference matches"]))

    def test_one_reference_per_program(self) -> None:
        self.ref("toy/opsem/toy.lean", "theorem toy_ok : True := trivial -- FAKE_PASS_OK\n")
        self.ref("toy/wp/toy.lean", "theorem toy_ok : True := trivial -- FAKE_PASS_OK\n")
        code, lines = self.run_refs()
        self.assertEqual(code, 1, lines)
        self.assertEqual(lines[0], "FAIL toy/toy: 2 references (one per program): opsem, wp")
        self.assertIn("duplicated benches 1,", lines[-1])

    def test_complete(self) -> None:
        self.ref("toy/opsem/toy.lean", "theorem toy_ok : True := trivial -- FAKE_PASS_OK\n")
        out = io.StringIO()
        refs = check_refs.find_references(self.root)
        self.assertEqual(check_refs.run(self.root, self.grader, refs, 2, out, complete=True), 0, out.getvalue())
        self.assertIn("benches without reference 0", out.getvalue())

    def test_bad_expected_file(self) -> None:
        self.expected({"toy": "maybe"})  # invalid verdict
        self.ref("toy/opsem/toy.lean", "-- FAKE_PASS_OK\n")
        code, lines = self.run_refs()
        self.assertEqual(code, 2)
        self.assertIn("bad entry", lines[0])

    def test_dry_run(self) -> None:
        self.expected({"toy": "ok"})
        self.ref("toy/opsem/toy.lean", "theorem toy_ok : True := trivial\n")
        out = io.StringIO()
        refs = check_refs.find_references(self.root)
        code = check_refs.run(self.root, None, refs, 2, out)
        self.assertEqual(code, 0, out.getvalue())
        self.assertIn("expects ok", out.getvalue())
        self.assertEqual(self.inst.calls(), [])

    def test_jobs_bound(self) -> None:
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            check_refs.main(["--jobs", "5"])


if __name__ == "__main__":
    unittest.main()
