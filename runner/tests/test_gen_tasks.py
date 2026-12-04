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

"""`tasks/gen_tasks.py` (and its wrapper `tasks/gen_textbook.py`):
templates, manifest, `--check`, on a fake library and on the committed
tree, for every family (pure text, no Lean)."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import re
import sys
import tempfile
import unittest
from pathlib import Path
from types import ModuleType

from lhlrun import tasks

REPO = Path(__file__).resolve().parents[2]


def load_gen() -> ModuleType:
    spec = importlib.util.spec_from_file_location("gen_tasks", REPO / "tasks" / "gen_tasks.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["gen_tasks"] = module
    spec.loader.exec_module(module)
    return module


gen = load_gen()
TEXTBOOK = gen.FAMILIES["textbook"]
SVD = gen.FAMILIES["svd"]

PROGRAM = """/-
  Textbook benchmark `{bench}`: program and specification.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.{name}

def mainBody : Cmd := SKIP

def program : Program where
  ints := []
  arrays := []
  procs := [("main", proc [] [] mainBody)]
  main := "main"

def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Textbook.{name}
"""

#: An SV-COMP program module: its header names the module, not the bench.
SVD_PROGRAM = PROGRAM.replace("Textbook benchmark `{bench}`", "SV-COMP benchmark `{name}`").replace(
    "LHL.Bench.Textbook", "LHL.Bench.Svd")

OTHER_FAMILY = '{"family": "aaa", "arm": "wp", "bench": "z", "offered": ["z_ok"]}\n'


def add_family(root: Path, directory: str, program: str, names: tuple[str, ...]) -> None:
    d = root / "LHL" / "Bench" / directory
    d.mkdir(parents=True)
    index = []
    for n in names:
        (d / f"{n}.lean").write_text(program.format(name=n, bench=n[0].lower() + n[1:]))
        (d / f"{n}Wf.lean").write_text(f"import LHL.Bench.{directory}.{n}\n")
        index += [f"import LHL.Bench.{directory}.{n}", f"import LHL.Bench.{directory}.{n}Wf"]
    (root / "LHL" / "Bench" / f"{directory}.lean").write_text("\n".join(index) + "\n")


def fake_root(base: Path, names: tuple[str, ...] = ("FooA", "FooB", "Bar")) -> Path:
    root = base / "root"
    add_family(root, "Textbook", PROGRAM, names)
    (root / "arms").mkdir()
    for arm, scope in (("opsem", "LHL.Opsem.Scope"), ("wp", "LHL.WP.WPHelpers")):
        (root / "arms" / f"{arm}.json").write_text(json.dumps({"arm": arm, "scope": scope}))
    (root / "tasks").mkdir()
    (root / "tasks" / "manifest.jsonl").write_text(OTHER_FAMILY)
    return root


def run_main(*argv: str) -> tuple[int, str]:
    """`main` with `--family textbook` unless `argv` names a family."""
    out = io.StringIO()
    if "--family" not in argv:
        argv = ("--family", "textbook", *argv)
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
        code = gen.main(list(argv))
    return code, out.getvalue()


class GenerateTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = fake_root(Path(self._tmp.name))

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_generate_then_check(self) -> None:
        code, out = run_main("--root", str(self.root), "--check")
        self.assertEqual(code, 1, out)
        self.assertIn("stale: tasks/textbook/opsem/fooA.lean", out)
        code, out = run_main("--root", str(self.root))
        self.assertEqual(code, 0, out)
        self.assertIn("6 templates", out)
        code, out = run_main("--root", str(self.root), "--check")
        self.assertEqual(code, 0, out)
        self.assertIn("textbook: 6 templates, manifest; up to date", out.splitlines())
        text = (self.root / "tasks" / "textbook" / "wp" / "fooB.lean").read_text()
        self.assertTrue(text.split("\n")[1:3] == ["import LHL.WP.WPHelpers", "import LHL.Bench.Textbook.FooB"], text)
        self.assertIn("theorem fooB_ok : Holds FooB.spec FooB.program := by\n  sorry\n", text)
        self.assertIn("theorem fooB_not_ok : ¬ Holds FooB.spec FooB.program := by\n  sorry\n", text)

    def test_uniform_preamble(self) -> None:
        run_main("--root", str(self.root))
        preambles = set()
        for p in (self.root / "tasks" / "textbook").rglob("*.lean"):
            text = p.read_text()
            head = text[: text.index(tasks.START_MARKER)]
            preambles.add("\n".join(ln for ln in head.splitlines() if not ln.startswith(("import ", "--"))))
        self.assertEqual(len(preambles), 1, preambles)
        self.assertIn("set_option maxHeartbeats 4000000", preambles.pop())

    def test_manifest_loads_and_keeps_other_families(self) -> None:
        run_main("--root", str(self.root))
        lines = (self.root / "tasks" / "manifest.jsonl").read_text().splitlines()
        self.assertEqual(lines[0], OTHER_FAMILY.strip())
        ids = [tuple(json.loads(ln)[k] for k in ("family", "arm", "bench")) for ln in lines]
        self.assertEqual(ids, sorted(ids))
        m = tasks.load_manifest(self.root)
        self.assertEqual(len(m), 7)
        t = tasks.load_task(self.root, "textbook/opsem/bar")
        self.assertEqual((t.arm, t.offered, t.program_module), ("opsem", ("bar_ok", "bar_not_ok"),
                                                                "LHL.Bench.Textbook.Bar"))
        self.assertEqual(tasks.load_task(self.root, "tasks/textbook/opsem/bar.lean"), t)

    def test_check_finds_edits_and_strays(self) -> None:
        run_main("--root", str(self.root))
        tpl = self.root / "tasks" / "textbook" / "opsem" / "bar.lean"
        tpl.write_text(tpl.read_text().replace("sorry", "trivial", 1))
        stray = self.root / "tasks" / "textbook" / "hoare" / "old.lean"
        stray.parent.mkdir()
        stray.write_text("x")
        self.assertEqual(gen.stale_files(self.root, TEXTBOOK), ["tasks/textbook/hoare/old.lean",
                                                      "tasks/textbook/opsem/bar.lean"])
        run_main("--root", str(self.root))
        self.assertFalse(stray.exists())
        self.assertEqual(gen.stale_files(self.root, TEXTBOOK), [])

    def test_renamed_module_regenerates(self) -> None:
        run_main("--root", str(self.root))
        d = self.root / "LHL" / "Bench" / "Textbook"
        (d / "Bar.lean").rename(d / "Baz.lean")
        (d / "Baz.lean").write_text(PROGRAM.format(name="Baz", bench="baz"))
        idx = self.root / "LHL" / "Bench" / "Textbook.lean"
        idx.write_text(idx.read_text().replace("Textbook.Bar\n", "Textbook.Baz\n"))
        self.assertIn("tasks/textbook/opsem/bar.lean", gen.stale_files(self.root, TEXTBOOK))
        run_main("--root", str(self.root))
        self.assertTrue((self.root / "tasks" / "textbook" / "wp" / "baz.lean").exists())
        self.assertFalse((self.root / "tasks" / "textbook" / "wp" / "bar.lean").exists())
        self.assertNotIn('"bar"', (self.root / "tasks" / "manifest.jsonl").read_text())

    def test_refuses_bad_modules(self) -> None:
        d = self.root / "LHL" / "Bench" / "Textbook"
        good = (d / "Bar.lean").read_text()
        bad = {
            "no spec": good.replace("def spec : Spec", "def spec' : Spec"),
            "a theorem": good + "\ntheorem helper : True := trivial\n",
            "bench name": good.replace("`bar`", "`other`"),
            "namespace": good.replace("namespace LHL.Bench.Textbook.Bar", "namespace X"),
        }
        for label, text in bad.items():
            with self.subTest(label):
                (d / "Bar.lean").write_text(text)
                code, out = run_main("--root", str(self.root))
                self.assertEqual(code, 2, out)
        (d / "Bar.lean").write_text(good)
        (d / "Extra.lean").write_text(PROGRAM.format(name="Extra", bench="extra"))  # not in Textbook.lean
        code, out = run_main("--root", str(self.root))
        self.assertEqual(code, 2)
        self.assertIn("not imported ['Extra']", out)

    def test_jobs_bound(self) -> None:
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            gen.main(["--family", "textbook", "--root", str(self.root), "--build", "--jobs", "5"])

    def test_family_required_and_known(self) -> None:
        for argv in (["--root", str(self.root)], ["--family", "nope", "--root", str(self.root)]):
            with self.subTest(argv=argv), self.assertRaises(SystemExit), \
                    contextlib.redirect_stderr(io.StringIO()):
                gen.main(argv)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(gen.main(["--root", str(self.root)], family="textbook"), 0)  # the wrapper's call
        self.assertIn("textbook: 6 templates", out.getvalue())

    def test_ok_statement_from_arm_file(self) -> None:
        (self.root / "arms" / "hoare.json").write_text(json.dumps({
            "arm": "hoare", "scope": "LHL.Hoare.HoareHelpers",
            "ok_statement": "LHL.Hoare.ProgramProvable {spec} {program}"}))
        code, out = run_main("--root", str(self.root))
        self.assertEqual(code, 0, out)
        self.assertIn("9 templates", out)
        text = (self.root / "tasks" / "textbook" / "hoare" / "fooA.lean").read_text()
        self.assertIn("import LHL.Hoare.HoareHelpers\n", text)
        self.assertIn("theorem fooA_ok : LHL.Hoare.ProgramProvable FooA.spec FooA.program := by\n", text)
        self.assertIn("theorem fooA_not_ok : ¬ Holds FooA.spec FooA.program := by\n", text)
        # arms without the field keep Holds
        self.assertIn("theorem fooA_ok : Holds FooA.spec FooA.program := by\n",
                      (self.root / "tasks" / "textbook" / "wp" / "fooA.lean").read_text())
        t = tasks.load_task(self.root, "tasks/textbook/hoare/fooA.lean")
        self.assertEqual((t.arm, t.id), ("hoare", "textbook/hoare/fooA"))

    def test_bad_ok_statement(self) -> None:
        for bad in ("Provable {spec}", "P {spec} {program} {other}", 7, "P {spec}\n{program}"):
            with self.subTest(bad=bad):
                (self.root / "arms" / "hoare.json").write_text(json.dumps({
                    "arm": "hoare", "scope": "LHL.Hoare.HoareHelpers", "ok_statement": bad}))
                code, out = run_main("--root", str(self.root))
                self.assertEqual(code, 2, out)
                self.assertIn("ok_statement", out)


class SvdFamilyTest(unittest.TestCase):
    """The svd family: same template shape, its own directory, header and
    preamble; the two families share the manifest without touching each other."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = fake_root(Path(self._tmp.name))
        add_family(self.root, "Svd", SVD_PROGRAM, ("ArraysCopyA", "LoopsMono1_1B"))

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_templates_and_manifest(self) -> None:
        code, out = run_main("--root", str(self.root), "--family", "svd")
        self.assertEqual(code, 0, out)
        self.assertIn("svd: 4 templates, manifest", out)
        text = (self.root / "tasks" / "svd" / "wp" / "loopsMono1_1B.lean").read_text()
        self.assertEqual(text.split("\n")[:3], ["-- Task template, generated by tasks/gen_tasks.py --family svd; "
                                                "do not edit.", "import LHL.WP.WPHelpers",
                                                "import LHL.Bench.Svd.LoopsMono1_1B"])
        self.assertIn("\nnamespace LHL.Task\nopen LHL LHL.Bench.Svd\n", text)
        self.assertIn("theorem loopsMono1_1B_ok : Holds LoopsMono1_1B.spec LoopsMono1_1B.program := by\n", text)
        self.assertIn("theorem loopsMono1_1B_not_ok : ¬ Holds LoopsMono1_1B.spec LoopsMono1_1B.program := by\n",
                      text)
        t = tasks.load_task(self.root, "svd/opsem/arraysCopyA")
        self.assertEqual((t.family, t.offered, t.program_module),
                         ("svd", ("arraysCopyA_ok", "arraysCopyA_not_ok"), "LHL.Bench.Svd.ArraysCopyA"))
        self.assertEqual(tasks.load_task(self.root, "tasks/svd/opsem/arraysCopyA.lean"), t)
        self.assertEqual(len(tasks.select(self.root, family="svd")), 4)

    def test_families_keep_each_other(self) -> None:
        run_main("--root", str(self.root), "--family", "textbook")
        run_main("--root", str(self.root), "--family", "svd")
        self.assertEqual(gen.stale_files(self.root, TEXTBOOK), [])
        self.assertEqual(gen.stale_files(self.root, SVD), [])
        m = tasks.load_manifest(self.root)
        self.assertEqual(sorted({t.family for t in m.values()}), ["aaa", "svd", "textbook"])
        self.assertEqual(len(m), 1 + 6 + 4)
        run_main("--root", str(self.root), "--family", "textbook")  # rewriting one family keeps the other
        self.assertEqual(len(tasks.load_manifest(self.root)), 11)

    def test_new_program_is_picked_up_from_the_index(self) -> None:
        run_main("--root", str(self.root), "--family", "svd")
        d = self.root / "LHL" / "Bench" / "Svd"
        (d / "RecNew.lean").write_text(SVD_PROGRAM.format(name="RecNew", bench="recNew"))
        code, out = run_main("--root", str(self.root), "--family", "svd")
        self.assertEqual(code, 2, out)  # on disk, not in Svd.lean
        idx = self.root / "LHL" / "Bench" / "Svd.lean"
        idx.write_text(idx.read_text() + "import LHL.Bench.Svd.RecNew\n")
        code, out = run_main("--root", str(self.root), "--family", "svd")
        self.assertEqual(code, 0, out)
        self.assertIn("svd: 6 templates", out)
        self.assertTrue((self.root / "tasks" / "svd" / "opsem" / "recNew.lean").exists())

    def test_header_must_name_the_module(self) -> None:
        f = self.root / "LHL" / "Bench" / "Svd" / "ArraysCopyA.lean"
        f.write_text(f.read_text().replace("`ArraysCopyA`", "`arraysCopyA`"))
        code, out = run_main("--root", str(self.root), "--family", "svd")
        self.assertEqual(code, 2, out)
        self.assertIn("header names", out)


#: Template paths `fake_build` refuses.
REFUSE: set[str] = set()


def fake_build(template: Path, out: Path, arm_name: str | None = None) -> dict[str, object]:
    """Stands in for `grade/build_template.build`: the artefacts, no Lean."""
    text = template.read_text()
    m = re.search(r"theorem (\w+)_ok : (.*) := by", text)
    n = re.search(r"theorem \w+_not_ok : ¬ (.*) := by", text)
    assert m is not None and n is not None
    bench, stmt, refuted = m.group(1), m.group(2), n.group(1)
    if str(template) in REFUSE:
        raise ValueError(f"{template} does not compile")
    out.mkdir(parents=True, exist_ok=True)
    (out / "Template.olean").write_text("olean")
    offered = [{"name": f"LHL.Task.{bench}_not_ok", "type": f"¬{refuted}", "type_hash": "2", "level_params": []},
               {"name": f"LHL.Task.{bench}_ok", "type": stmt, "type_hash": "1", "level_params": []}]
    record: dict[str, object] = {"template": str(template), "olean_sha256": "abc", "arm": arm_name,
                                 "offered": offered, "toolchain": "leanprover/lean4:v4.35.0"}
    (out / "frozen.json").write_text(json.dumps(record))
    return record


class ClosureDigestTest(unittest.TestCase):
    def test_digest_follows_the_import_closure(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            lib = root / ".lake" / "build" / "lib" / "lean" / "M"
            lib.mkdir(parents=True)
            (root / "M").mkdir()
            for m, imports in {"A": ["M.B", "Lean"], "B": [], "C": []}.items():
                (root / "M" / f"{m}.lean").write_text("".join(f"import {i}\n" for i in imports))
                (lib / f"{m}.olean").write_text(m)

            def digest() -> str:
                gen._olean_sha.cache_clear()
                return gen.closure_digest(root, ["M.A"])

            d0 = digest()
            (lib / "C.olean").write_text("changed")  # not in the closure
            self.assertEqual(digest(), d0)
            (lib / "B.olean").write_text("changed")  # imported by A
            self.assertNotEqual(digest(), d0)


class StatementsTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = fake_root(Path(self._tmp.name))
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        run_main("--root", str(self.root))
        self._saved = sys.modules.get("build_template")
        sys.modules["build_template"] = ModuleType("build_template")
        sys.modules["build_template"].build = fake_build  # type: ignore[attr-defined]

    def tearDown(self) -> None:
        if self._saved is None:
            sys.modules.pop("build_template", None)
        else:
            sys.modules["build_template"] = self._saved
        self._tmp.cleanup()

    def test_check_without_artefacts_says_so(self) -> None:
        code, out = run_main("--root", str(self.root), "--check")
        self.assertEqual(code, 0, out)
        self.assertIn("statements: not checked (artefacts missing or stale for 6 of 6 templates", out)

    def test_build_writes_statements_and_check_verifies_them(self) -> None:
        code, out = run_main("--root", str(self.root), "--build", "--jobs", "2")
        self.assertEqual(code, 0, out)
        self.assertIn("artefacts: 6 templates, built 6", out)
        path = self.root / "tasks" / "textbook" / "statements.jsonl"
        lines = [json.loads(ln) for ln in path.read_text().splitlines()]
        self.assertEqual([e["id"] for e in lines], sorted(e["id"] for e in lines))
        first = lines[0]
        self.assertEqual(first, {"id": "textbook/opsem/bar", "toolchain": "leanprover/lean4:v4.35.0", "offered": [
            {"name": "LHL.Task.bar_ok", "type": "Holds Bar.spec Bar.program", "type_hash": "1"},
            {"name": "LHL.Task.bar_not_ok", "type": "¬Holds Bar.spec Bar.program", "type_hash": "2"}]})
        self.assertNotIn(str(self.root), path.read_text())  # no absolute path, no olean sha
        self.assertNotIn("olean", path.read_text())
        code, out = run_main("--root", str(self.root), "--check")
        self.assertEqual(code, 0, out)
        self.assertIn("manifest, statements; up to date", out)
        # a second build reuses the artefacts
        code, out = run_main("--root", str(self.root), "--build")
        self.assertIn("fresh 6", out)
        self.assertIn("unchanged", out)
        # a changed frozen statement is stale
        frozen = self.root / ".lake" / "build" / "tasks" / "textbook" / "wp" / "fooA" / "frozen.json"
        frozen.write_text(frozen.read_text().replace("Holds FooA", "Holds FooB"))
        code, out = run_main("--root", str(self.root), "--check")
        self.assertEqual(code, 1, out)
        self.assertIn("stale: tasks/textbook/statements.jsonl", out)

    def test_stale_artefacts_are_not_compared(self) -> None:
        run_main("--root", str(self.root), "--build")
        path = self.root / "tasks" / "textbook" / "statements.jsonl"
        path.write_text("edited\n")
        tpl = self.root / "tasks" / "textbook" / "opsem" / "bar.lean"
        tpl.write_text(tpl.read_text() + "\n")  # template stale -> its artefact stamp is stale too
        code, out = run_main("--root", str(self.root), "--check")
        self.assertEqual(code, 1)
        self.assertIn("stale: tasks/textbook/opsem/bar.lean", out)
        self.assertIn("statements: not checked (artefacts missing or stale for 1 of 6", out)

    def test_refused_template_writes_no_statements(self) -> None:
        REFUSE.add(str(self.root / "tasks" / "textbook" / "opsem" / "bar.lean"))
        try:
            code, out = run_main("--root", str(self.root), "--build")
        finally:
            REFUSE.clear()
        self.assertEqual(code, 1, out)
        self.assertIn("REFUSED tasks/textbook/opsem/bar.lean", out)
        self.assertFalse((self.root / "tasks" / "textbook" / "statements.jsonl").exists())


class CommittedTreeTest(unittest.TestCase):
    """The committed templates and manifest of every family are what the
    generator writes, and carry no expected verdict."""

    def test_up_to_date(self) -> None:
        for fam in gen.FAMILIES.values():
            with self.subTest(fam.name):
                self.assertEqual(gen.stale_files(REPO, fam), [], f"run {fam.generator}")

    def test_every_program_in_every_arm(self) -> None:
        for fam in gen.FAMILIES.values():
            if fam.name == "blogpost":
                continue  # a fixed list, below
            with self.subTest(fam.name):
                m = tasks.select(REPO, family=fam.name)
                programs = gen.read_benches(REPO, fam)  # clib: one per procedure and per driver
                self.assertEqual(len(m), len(programs) * len(gen.SEQUENTIAL_ARMS))
                self.assertEqual({t.arm for t in m}, {"opsem", "hoare", "wp", "vcgen"})

    def test_blogpost_is_the_fixed_list(self) -> None:
        """quickSortRec in opsem and vcgen, the three concurrent programs
        in conc-opsem and conc-rg: 8 tasks, `_ok` alone."""
        m = tasks.select(REPO, family="blogpost")
        self.assertEqual(sorted(t.id for t in m), sorted(
            [f"blogpost/{a}/quickSortRec" for a in ("opsem", "vcgen")]
            + [f"blogpost/{a}/{b}" for a in ("conc-opsem", "conc-rg")
               for b in ("parallelQuickSort", "gcCoarse", "gcFine")]))
        for t in m:
            self.assertEqual(t.offered, (f"{t.bench}_ok",))

    def test_conc_rg_forbidden_list_matches_scope_test(self) -> None:
        """`concurrency/LHLConc/Tests/Scope.lean` checks the worked example
        against a copy of `arms/conc-rg.json`'s forbidden constants."""
        arm = json.loads((REPO / "arms" / "conc-rg.json").read_text())
        test = (REPO / "concurrency" / "LHLConc" / "Tests" / "Scope.lean").read_text()
        block = test[test.index("def conc_rg_forbidden"):].split("]", 1)[0]
        self.assertEqual(re.findall(r"`([\w.]+)", block), arm["proof_forbidden_constants"])

    def test_statements_match_manifest(self) -> None:
        for fam in gen.FAMILIES.values():
            path = REPO / fam.statements
            if fam.name != "textbook" and not path.exists():
                continue  # written by --build; textbook's is always committed
            with self.subTest(fam.name):
                entries = [json.loads(ln) for ln in path.read_text().splitlines()]
                self.assertEqual([e["id"] for e in entries],
                                 sorted(t.id for t in tasks.select(REPO, family=fam.name)))
                offered = {t.id: t.offered for t in tasks.select(REPO, family=fam.name)}
                for e in entries:
                    bench = e["id"].rsplit("/", 1)[1]
                    pair = [f"LHL.Task.{bench}_ok", f"LHL.Task.{bench}_not_ok"]
                    # clib and blogpost offer `_ok` alone (every statement holds)
                    want = pair[:1] if fam.name in ("clib", "blogpost") else pair
                    self.assertEqual([o["name"] for o in e["offered"]], want)
                    self.assertEqual([f"LHL.Task.{n}" for n in offered[e["id"]]], want)
                    self.assertEqual(set(e), {"id", "offered", "toolchain"})

    def test_clib_assembly_tests_up_to_date(self) -> None:
        """The assembly tests (`LHL/Tests/ClibAssembly/`) take their
        hypotheses from the clib templates: regenerated with them."""
        import subprocess
        import sys as _sys
        run = subprocess.run([_sys.executable, str(REPO / "tasks" / "gen_clib_assembly.py"), "--check"],
                             capture_output=True, text=True, timeout=120)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def test_no_verdict_leak(self) -> None:
        leak = re.compile(r"buggy|\bbug\b|_bad\b|unsafe|\bsafe\b|correct|_true\b|_false\b", re.IGNORECASE)
        manifest = (REPO / "tasks" / "manifest.jsonl").read_text()
        for fam in gen.FAMILIES.values():
            files = [REPO / "tasks" / "manifest.jsonl",
                     *sorted((REPO / "tasks" / fam.name).rglob("*.lean")),
                     *sorted((REPO / "tasks" / fam.name).glob("*.jsonl"))]
            for f in files:
                with self.subTest(str(f.relative_to(REPO))):
                    self.assertIsNone(leak.search(f.read_text()))


if __name__ == "__main__":
    unittest.main()
