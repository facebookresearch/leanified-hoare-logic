#!/usr/bin/env python3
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

"""Generate the task templates of a benchmark family and their manifest entries.

    python3 tasks/gen_tasks.py --family F            write the templates, update tasks/manifest.jsonl
    python3 tasks/gen_tasks.py --family F --check    exit 1 if a committed file is not what would be written
    python3 tasks/gen_tasks.py --family F --build [--jobs N] [--force]
                                                     also build the frozen artefacts and write
                                                     tasks/F/statements.jsonl (needs
                                                     `lake build LHL lhl-elab lhl-check`, and the
                                                     family's modules: `lake build LHL.Bench.Svd`)

Families (`FAMILIES`): `textbook` (`LHL/Bench/Textbook`, also run by
`tasks/gen_textbook.py`), `svd` (`LHL/Bench/Svd`, SV-COMP), `clib` and
`blogpost`.  `textbook` and `svd` differ only in their program directory,
the header line of a program module and the module prefix their preamble
opens.  These three families are posed in the four sequential arms
(`SEQUENTIAL_ARMS`); an arm file outside a family's arms (the concurrent
arms) gives it no template.

`blogpost` is a fixed list (`BLOGPOST`): per bench, its program module,
its specification and program terms, and its arms (the sequential
`quickSortRec` in opsem and vcgen; the concurrent `parallelQuickSort`,
`gcCoarse`, `gcFine` of `LHLConc` in `conc-opsem` and `conc-rg`).  It
offers `_ok` alone (every statement holds), with the arm's `ok_statement`
on the bench's terms; its preamble opens `LHL` only, so the statement
terms are written in full.

`clib` is per procedure: one task per procedure of a library's contract
table (bench `<lib>_<procedure>`) and one per driver's `main` (bench
`<driver>`), read from `tasks/clib/procs.json`, `_ok` alone.
The statement depends on the arm: in opsem, `ProcHolds <contract> F "<p>"`
with one hypothesis `ProcHolds <c_q> F "<q>"` per direct callee that has a
contract (`Holds spec program` for a `main`); in hoare, wp and vcgen, the
method's derivation of the body under the table `specContracts F
contractTable` (`LHL.Hoare.ProcHoare`, `LHL.WP.ProcWp`, `LHL.Vcgen.ProcVC`
with the annotations `tableAnnots contractTable`; for a `main`,
`MainHoare`, `ProgramWp`, `MainVC`), with no hypothesis: the callees'
contracts are in the table.  `F` is the library's table
(`<Lib>.Specs.library.table`) for a procedure, the driver's
`program.table` for a `main`.

For every program module `LHL/Bench/<Dir>/<Name>.lean` (bench `<name>`,
the module name with its first letter lowered, listed by
`LHL/Bench/<Dir>.lean`) and every arm of `arms/*.json`, the template
`tasks/<family>/<arm>/<name>.lean` (docs/PROTOCOL.md §2.1): the arm's
scope import, the program import, the family's uniform preamble, and one
region offering the pair
`<name>_ok : <ok>` / `<name>_not_ok : ¬ Holds <Name>.spec <Name>.program`,
both `sorry`.  `<ok>` is the arm's `ok_statement` (`arms/<arm>.json`, e.g.
`LHL.Hoare.ProgramProvable {spec} {program}`) with `{spec}`, `{program}`
replaced by `<Name>.spec`, `<Name>.program`; an arm without one (opsem) has
`Holds <Name>.spec <Name>.program`.  Everything arm-specific comes from
`arms/*.json`.  Nothing in a template or in the manifest depends on the
expected verdict.

The manifest (`tasks/manifest.jsonl`, shared by every family) is rewritten
with this family's entries replaced and all entries sorted by id
(`family/arm/bench`).

`--build` runs `grade/build_template.py` on each template, writing
`Template.olean`, `template.json` and `frozen.json` under
`.lake/build/tasks/<family>/<arm>/<name>/`: the trusted artefacts live with
the library build (PROTOCOL §2.2) and are not committed.  A template is
rebuilt when its source, the toolchain, or the `.olean` of a module of its
import closure changed since the last build (`stamp.json`), or with
`--force`.  At most `--jobs` (≤ 4) builds run at once.  After a complete
build it writes `tasks/<family>/statements.jsonl` (committed): per task,
its id, the offered theorems with their frozen types (pretty-printed) and
type hashes, and the toolchain, read from the artefacts' `frozen.json`.

`--check` compares the templates and the manifest with what would be
written; when every artefact is present and up to date it also compares
`statements.jsonl`, and otherwise says that it did not.
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import json
import re
import sys
import tomllib
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

ROOT = Path(__file__).resolve().parents[1]
MAX_JOBS = 4
#: The arms of the textbook, svd and clib families.
SEQUENTIAL_ARMS: tuple[str, ...] = ("hoare", "opsem", "vcgen", "wp")


@dataclass(frozen=True)
class Family:
    """A benchmark family: its programs are the modules
    `LHL/Bench/<directory>/<Name>.lean` listed by `LHL/Bench/<directory>.lean`."""

    name: str  # `textbook`: task ids, `tasks/<name>/`
    directory: str  # `Textbook`: `LHL/Bench/<directory>`, module prefix `LHL.Bench.<directory>`
    #: The header line of a program module: "<header> `<x>`", `x` the bench
    #: name (`header_names = "bench"`) or the module name (`"module"`).
    header: str
    header_names: Literal["bench", "module"]
    #: The command named in the first line of every template.
    generator: str
    #: The namespaces the preamble opens (default `LHL <module prefix>`).
    opens: str | None = None
    #: The arms its benches are posed in (a bench may name fewer, `Bench.arms`).
    arms: tuple[str, ...] = SEQUENTIAL_ARMS

    @property
    def module_prefix(self) -> str:
        return f"LHL.Bench.{self.directory}"

    @property
    def preamble(self) -> str:
        """The family's uniform preamble (PROTOCOL §2.1, §10.9): the same in every arm."""
        opens = self.opens or f"LHL {self.module_prefix}"
        return f"set_option maxHeartbeats 4000000\n\nnamespace LHL.Task\nopen {opens}\n"

    @property
    def statements(self) -> str:
        """The frozen statements of the family, from the built artefacts:
        one line per task (id, offered theorems with their pretty-printed
        types and type hashes, toolchain).  Committed, so a library change
        that alters a statement shows in the diff."""
        return f"tasks/{self.name}/statements.jsonl"


FAMILIES: dict[str, Family] = {
    "textbook": Family(name="textbook", directory="Textbook", header="Textbook benchmark", header_names="bench",
                       generator="tasks/gen_textbook.py"),
    "svd": Family(name="svd", directory="Svd", header="SV-COMP benchmark", header_names="module",
                  generator="tasks/gen_tasks.py --family svd"),
    "blogpost": Family(name="blogpost", directory="", header="", header_names="bench",
                       generator="tasks/gen_tasks.py --family blogpost", opens="LHL",
                       arms=("conc-opsem", "conc-rg", "opsem", "vcgen")),
}

#: The blogpost family: (bench, program module, spec term, program term, arms).
BLOGPOST: tuple[tuple[str, str, str, str, tuple[str, ...]], ...] = (
    ("quickSortRec", "LHL.Bench.Textbook.QuickSortRec", "LHL.Bench.Textbook.QuickSortRec.spec",
     "LHL.Bench.Textbook.QuickSortRec.program", ("opsem", "vcgen")),
    ("parallelQuickSort", "LHLConc.Bench.ParallelQuickSort", "LHL.Conc.Programs.ParallelQuickSort.spec",
     "LHL.Conc.Programs.ParallelQuickSort.program", ("conc-opsem", "conc-rg")),
    ("gcCoarse", "LHLConc.Bench.OnTheFlyGC", "LHL.Conc.Programs.OnTheFlyGC.spec",
     "LHL.Conc.Programs.OnTheFlyGC.gcCoarse", ("conc-opsem", "conc-rg")),
    ("gcFine", "LHLConc.Bench.OnTheFlyGC", "LHL.Conc.Programs.OnTheFlyGC.spec",
     "LHL.Conc.Programs.OnTheFlyGC.gcFine", ("conc-opsem", "conc-rg")),
)

TEMPLATE = """-- Task template, generated by {generator}; do not edit.
import {scope}
import {module}

{preamble}
-- !task @start
theorem {bench}_ok : {ok_statement} := by
  sorry

theorem {bench}_not_ok : ¬ Holds {name}.spec {name}.program := by
  sorry
-- !task @end

end LHL.Task
"""


#: A template offering `_ok` alone (clib, blogpost).
OK_ONLY_TEMPLATE = """-- Task template, generated by {generator}; do not edit.
import {scope}
import {module}

{preamble}
-- !task @start
theorem {bench}_ok{binders} :
    {statement} := by
  sorry
-- !task @end

end LHL.Task
"""


class GenError(ValueError):
    """A program module or arm file the generator cannot use."""


@dataclass(frozen=True)
class ClibUnit:
    """A clib per-procedure task: a procedure against its contract, or a
    driver's `main` against its claim (`proc` is `None`)."""

    lib: str  # `Lwip`
    param: int | None  # lmdb's `logn`
    proc: str | None
    contract: str | None  # the procedure's contract term, relative to `LHL.Bench.Clib`
    #: (callee, contract term) for each direct callee with a contract.
    callees: tuple[tuple[str, str], ...]
    driver: str | None = None  # `LHL.Bench.ClibMain.LwipMain4`, for a `main`

    def lib_term(self, name: str) -> str:
        """`<Lib>.Specs.<name>`, applied to `logn` when the library has one."""
        t = f"{self.lib}.Specs.{name}"
        return f"({t} {self.param})" if self.param is not None else t

    @property
    def table(self) -> str:
        if self.driver is not None:
            return f"{self.driver}.program.table"
        return f"{self.lib_term('library')}.table"

    def statement(self, arm: str) -> tuple[str, str]:
        """(binders, conclusion) of the `_ok` theorem in `arm`."""
        F, T = self.table, self.lib_term("contractTable")
        gamma = f"(specContracts {F} {T})"
        if arm == "opsem":
            binders = "".join(f'\n    (h_{q.lstrip("_")} : ProcHolds {c} {F} "{q}")' for q, c in self.callees)
            if self.driver is not None:
                return binders, f"Holds {self.driver}.spec {self.driver}.program"
            return binders, f'ProcHolds {self.contract} {F} "{self.proc}"'
        if self.driver is not None:
            m = self.driver
            return "", {
                "hoare": f"LHL.Hoare.MainHoare {gamma} {m}.spec {m}.program",
                "wp": f"LHL.WP.ProgramWp {gamma} {m}.spec {m}.program",
                "vcgen": f"∃ invs cuts, LHL.Vcgen.MainVC {m}.program (LHL.Vcgen.tableAnnots {T}) {m}.spec invs cuts",
            }[arm]
        p, c = self.proc, self.contract
        return "", {
            "hoare": f'LHL.Hoare.ProcHoare {gamma} {c} {F} "{p}"',
            "wp": f'LHL.WP.ProcWp {gamma} {c} {F} "{p}"',
            "vcgen": (f"∃ invs cuts, LHL.Vcgen.ProcVC {F} (LHL.Vcgen.globalSlots {self.lib_term('library')})\n"
                      f'      (LHL.Vcgen.tableAnnots {T}) "{p}" {{ spec := {c}, invs := invs, cuts := cuts }}'),
        }[arm]


@dataclass(frozen=True)
class Bench:
    name: str  # module name, `AbsValA`
    bench: str  # bench name, `absValA`
    module: str  # `LHL.Bench.Textbook.AbsValA`
    #: A clib per-procedure task; `None` for the program families.
    unit: ClibUnit | None = None
    #: blogpost: the specification and program terms (`_ok` alone).
    terms: tuple[str, str] | None = None
    #: The arms this bench is posed in; `None`: every arm of its family.
    arms: tuple[str, ...] | None = None

    @property
    def offered(self) -> list[str]:
        """The offered theorems: `_ok` alone for clib and blogpost (every
        statement holds), else the pair."""
        if self.unit is not None or self.terms is not None:
            return [f"{self.bench}_ok"]
        return [f"{self.bench}_ok", f"{self.bench}_not_ok"]


@dataclass(frozen=True)
class Arm:
    name: str
    scope: str
    #: The `_ok` statement, `{spec}`/`{program}` to be filled; `None`: `Holds`.
    ok_statement: str | None = None

    def ok(self, spec: str, program: str) -> str:
        """The `_ok` statement of this arm for `spec` and `program`."""
        if self.ok_statement is None:
            return f"Holds {spec} {program}"
        return self.ok_statement.format(spec=spec, program=program)


def lower_first(s: str) -> str:
    return s[:1].lower() + s[1:]


def read_bench(fam: Family, path: Path) -> Bench:
    """The bench of one program module, checked against the shape the
    templates rely on: namespace `LHL.Bench.<Dir>.<Name>`, `def spec :
    Spec`, `def program : Program`, bench name `<name>` (or module name
    `<Name>`, per family) in the header."""
    name = path.stem
    prefix = fam.module_prefix
    text = path.read_text(encoding="utf-8")
    if not re.search(rf"^namespace {re.escape(prefix)}\.{re.escape(name)}\s*$", text, re.MULTILINE):
        raise GenError(f"{path}: no `namespace {prefix}.{name}`")
    for decl in ("def spec : Spec", "def program : Program"):
        if not re.search(rf"^{re.escape(decl)}\b", text, re.MULTILINE):
            raise GenError(f"{path}: no `{decl}`")
    if re.search(r"^\s*(theorem|lemma)\s", text, re.MULTILINE):
        raise GenError(f"{path}: a program module declares no theorem (PROTOCOL §11)")
    bench = lower_first(name)
    m = re.search(rf"^\s*{re.escape(fam.header)} `([^`]+)`", text, re.MULTILINE)
    named = bench if fam.header_names == "bench" else name
    if m and m.group(1) != named:
        raise GenError(f"{path}: header names `{m.group(1)}`, not `{named}` (module {name})")
    return Bench(name=name, bench=bench, module=f"{prefix}.{name}")


def _clib_term(term: str) -> str:
    """A contract term of `procs.json` relative to `LHL.Bench.Clib` (opened
    by the clib preamble), parenthesized when it is an application."""
    t = term.removeprefix("LHL.Bench.Clib.")
    return f"({t})" if " " in t else t


CLIB_PROCS = Path("tasks") / "clib" / "procs.json"


def clib_benches(root: Path) -> list[Bench]:
    """The clib per-procedure tasks of `tasks/clib/procs.json`: every
    procedure with a contract, then every driver's `main`."""
    data = json.loads((root / CLIB_PROCS).read_text(encoding="utf-8"))
    benches: list[Bench] = []
    contracts: dict[str, dict[str, str]] = {}
    for lib, entry in sorted(data["libs"].items()):
        contracts[lib] = {p["proc"]: _clib_term(p["contract"]) for p in entry["procs"]}
        for p in entry["procs"]:
            callees = tuple((q, contracts_of(data, lib, q)) for q in p["callees"] if contracts_of(data, lib, q))
            unit = ClibUnit(lib=lib, param=entry["param"], proc=p["proc"], contract=_clib_term(p["contract"]),
                            callees=callees)
            bench = f"{lib.lower()}_{p['proc'].lstrip('_')}"
            benches.append(Bench(name=bench, bench=bench, module=f"LHL.Bench.Clib.{lib}.Table", unit=unit))
    for m in data["mains"]:
        lib = m["lib"]
        driver = m["bench"][:1].upper() + m["bench"][1:]
        callees = tuple((q, contracts[lib][q]) for q in m["callees"] if q in contracts[lib])
        unit = ClibUnit(lib=lib, param=data["libs"][lib]["param"], proc=None, contract=None, callees=callees,
                        driver=f"LHL.Bench.ClibMain.{driver}")
        benches.append(Bench(name=driver, bench=m["bench"], module=f"LHL.Bench.ClibMain.{driver}", unit=unit))
    seen: set[str] = set()
    for b in benches:
        if b.bench in seen:
            raise GenError(f"clib: two tasks named {b.bench}")
        seen.add(b.bench)
    return benches


def contracts_of(data: dict[str, object], lib: str, proc: str) -> str | None:
    """The contract term of `proc` in `lib` (relative to `LHL.Bench.Clib`), if it has one."""
    libs = data["libs"]
    assert isinstance(libs, dict)
    for p in libs[lib]["procs"]:
        if p["proc"] == proc:
            return _clib_term(p["contract"])
    return None


@functools.cache
def source_dirs(root: Path) -> tuple[tuple[str, str], ...]:
    """(library, source directory) of every `[[lean_lib]]` of
    `lakefile.toml` with a `srcDir` (`LHLConc` in `concurrency`)."""
    path = root / "lakefile.toml"
    if not path.exists():
        return ()
    libs = tomllib.loads(path.read_text(encoding="utf-8")).get("lean_lib", [])
    return tuple((str(lib["name"]), str(lib["srcDir"])) for lib in libs if "srcDir" in lib)


def module_source(root: Path, module: str) -> Path:
    """The source file of a module of this repository: under its
    library's `srcDir` (`LHLConc.Syntax`: `concurrency/LHLConc/Syntax.lean`),
    else under the root."""
    rel = Path(*module.split(".")).with_suffix(".lean")
    head = module.split(".")[0]
    for lib, src in source_dirs(root):
        if head == lib:
            return root / src / rel
    return root / rel


def blogpost_benches(root: Path) -> list[Bench]:
    """The fixed benches of `BLOGPOST`, each checked against its program
    module: it exists, declares no theorem, and declares the spec and
    program terms (their last component, in the term's namespace)."""
    benches: list[Bench] = []
    for bench, module, spec, program, arms in BLOGPOST:
        path = module_source(root, module)
        if not path.exists():
            raise GenError(f"blogpost {bench}: no program module {module} ({path})")
        text = path.read_text(encoding="utf-8")
        if re.search(r"^\s*(theorem|lemma)\s", text, re.MULTILINE):
            raise GenError(f"{path}: a program module declares no theorem (PROTOCOL §11)")
        for term in (spec, program):
            ns, _, name = term.rpartition(".")
            if not re.search(rf"^namespace {re.escape(ns)}\s*$", text, re.MULTILINE) or not re.search(
                    rf"^(?:abbrev|def) {re.escape(name)}\b", text, re.MULTILINE):
                raise GenError(f"{path}: no `def {name}` in namespace {ns}")
        benches.append(Bench(name=bench, bench=bench, module=module, terms=(spec, program), arms=arms))
    return benches


def read_benches(root: Path, fam: Family) -> list[Bench]:
    """The programs of the family: the non-`Wf` modules `LHL/Bench/<Dir>.lean`
    imports, which must be exactly the non-`Wf` modules of the directory
    (clib: `clib_benches`; blogpost: `blogpost_benches`)."""
    if fam.name == "clib":
        return clib_benches(root)
    if fam.name == "blogpost":
        return blogpost_benches(root)
    directory = root / "LHL" / "Bench" / fam.directory
    on_disk = {p.stem for p in directory.glob("*.lean") if not p.stem.endswith("Wf")}
    index = (root / "LHL" / "Bench" / f"{fam.directory}.lean").read_text(encoding="utf-8")
    imported = {n for n in re.findall(rf"^import {re.escape(fam.module_prefix)}\.(\w+)\s*$", index, re.MULTILINE)
                if not n.endswith("Wf")}
    if on_disk != imported:
        raise GenError(f"LHL/Bench/{fam.directory}.lean and {directory} disagree: "
                       f"not imported {sorted(on_disk - imported)}, missing {sorted(imported - on_disk)}")
    benches = [read_bench(fam, directory / f"{n}.lean") for n in sorted(on_disk)]
    seen: dict[str, str] = {}
    for b in benches:
        if b.bench in seen:
            raise GenError(f"bench {b.bench} declared by {seen[b.bench]} and {b.name}")
        seen[b.bench] = b.name
    return benches


def read_arms(root: Path) -> list[Arm]:
    """The arms of `arms/*.json`: `arm`, `scope`, and the optional
    `ok_statement` (a statement with the placeholders `{spec}` and
    `{program}`; without it the `_ok` statement is `Holds {spec} {program}`)."""
    arms: list[Arm] = []
    for path in sorted((root / "arms").glob("*.json")):
        data: object = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict) or not isinstance(data.get("arm"), str) or not isinstance(
                data.get("scope"), str):
            raise GenError(f"{path}: not an arm file")
        ok = data.get("ok_statement")
        if ok is not None:
            if not isinstance(ok, str):
                raise GenError(f"{path}: ok_statement must be a string")
            try:
                filled = ok.format(spec="S", program="P")
            except (KeyError, IndexError, ValueError) as e:
                raise GenError(f"{path}: ok_statement may use only {{spec}} and {{program}}: {e}") from None
            if "{spec}" not in ok or "{program}" not in ok or "\n" in filled:
                raise GenError(f"{path}: ok_statement must use {{spec}} and {{program}}, on one line")
        arms.append(Arm(name=str(data["arm"]), scope=str(data["scope"]), ok_statement=ok))
    if not arms:
        raise GenError(f"no arm file in {root / 'arms'}")
    return arms


def tasks_of(root: Path, fam: Family) -> list[tuple[Arm, Bench]]:
    """(arm, bench) of every task of the family: each arm of `arms/*.json`
    among the family's arms, each bench posed in it (`Bench.arms`, else
    every arm of the family)."""
    benches, arms = read_benches(root, fam), read_arms(root)
    return [(a, b) for a in arms for b in benches if a.name in (b.arms or fam.arms) and a.name in fam.arms]


def template_path(fam: Family, arm: Arm, bench: Bench) -> str:
    return f"tasks/{fam.name}/{arm.name}/{bench.bench}.lean"


def render_template(fam: Family, arm: Arm, bench: Bench) -> str:
    if bench.unit is not None:
        binders, statement = bench.unit.statement(arm.name)
        return OK_ONLY_TEMPLATE.format(generator=fam.generator, scope=arm.scope, module=bench.module,
                                    preamble=fam.preamble, bench=bench.bench, binders=binders,
                                    statement=statement)
    if bench.terms is not None:
        return OK_ONLY_TEMPLATE.format(generator=fam.generator, scope=arm.scope, module=bench.module,
                                       preamble=fam.preamble, bench=bench.bench, binders="",
                                       statement=arm.ok(*bench.terms))
    return TEMPLATE.format(generator=fam.generator, scope=arm.scope, module=bench.module, preamble=fam.preamble,
                           bench=bench.bench, name=bench.name,
                           ok_statement=arm.ok(f"{bench.name}.spec", f"{bench.name}.program"))


def manifest_entry(fam: Family, arm: Arm, bench: Bench) -> dict[str, object]:
    return {
        "family": fam.name,
        "arm": arm.name,
        "bench": bench.bench,
        "template": template_path(fam, arm, bench),
        "offered": bench.offered,
        "program_module": bench.module,
    }


def _entry_id(entry: dict[str, object]) -> tuple[str, str, str]:
    return (str(entry.get("family")), str(entry.get("arm")), str(entry.get("bench")))


def render_manifest(root: Path, fam: Family, entries: list[dict[str, object]]) -> str:
    """The manifest with this family's entries replaced, sorted by id."""
    path = root / "tasks" / "manifest.jsonl"
    others: list[dict[str, object]] = []
    if path.exists():
        for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if not line.strip():
                continue
            entry = json.loads(line)
            if not isinstance(entry, dict):
                raise GenError(f"{path}:{n}: not an object")
            if entry.get("family") != fam.name:
                others.append(entry)
    every = sorted(others + entries, key=_entry_id)
    return "".join(json.dumps(e, ensure_ascii=False) + "\n" for e in every)


def expected_files(root: Path, fam: Family) -> dict[str, str]:
    """Every file the generator owns for `fam` (relative path -> content)."""
    work = tasks_of(root, fam)
    files = {template_path(fam, a, b): render_template(fam, a, b) for a, b in work}
    files["tasks/manifest.jsonl"] = render_manifest(root, fam, [manifest_entry(fam, a, b) for a, b in work])
    return files


def stale_files(root: Path, fam: Family) -> list[str]:
    """Generated files that differ from what would be written, and
    templates of the family that would not be written at all."""
    files = expected_files(root, fam)
    stale = [rel for rel, text in files.items()
             if not (root / rel).exists() or (root / rel).read_text(encoding="utf-8") != text]
    family_dir = root / "tasks" / fam.name
    if family_dir.exists():
        stale += [str(p.relative_to(root)) for p in sorted(family_dir.rglob("*.lean"))
                  if str(p.relative_to(root)) not in files]
    return sorted(stale)


def write_files(root: Path, fam: Family) -> list[str]:
    """Write the generated files, delete stale templates of the family;
    returns the paths that changed."""
    files = expected_files(root, fam)
    changed: list[str] = []
    for rel, text in files.items():
        path = root / rel
        if path.exists() and path.read_text(encoding="utf-8") == text:
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        changed.append(rel)
    family_dir = root / "tasks" / fam.name
    for p in sorted(family_dir.rglob("*.lean")):
        rel = str(p.relative_to(root))
        if rel not in files:
            p.unlink()
            changed.append(rel)
    return changed


# -- frozen artefacts --------------------------------------------------------


def _sha256(path: Path) -> str | None:
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


_IMPORT = re.compile(r"^import\s+(\S+)\s*$", re.MULTILINE)


@functools.cache
def _module_imports(root: Path, module: str) -> tuple[str, ...]:
    """The imports of a module of this repository (none for Lean's own)."""
    src = module_source(root, module)
    if not src.exists():
        return ()
    return tuple(_IMPORT.findall(src.read_text(encoding="utf-8")))


@functools.cache
def _olean_sha(root: Path, module: str) -> str | None:
    return _sha256(root / ".lake" / "build" / "lib" / "lean" / Path(*module.split(".")).with_suffix(".olean"))


def closure_digest(root: Path, modules: Sequence[str]) -> str:
    """One hash of the `.olean` of every repository module in the import
    closure of `modules`: a template's artefacts depend on its whole closure,
    not only on its scope and program modules (Lean's own modules are
    covered by the toolchain)."""
    seen: set[str] = set()
    todo = list(modules)
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo += _module_imports(root, m)
    h = hashlib.sha256()
    for m in sorted(seen):
        if module_source(root, m).exists():
            h.update(f"{m}\0{_olean_sha(root, m)}\0".encode())
    return h.hexdigest()


def build_stamp(root: Path, fam: Family, arm: Arm, bench: Bench) -> dict[str, str | None]:
    return {
        "template": _sha256(root / template_path(fam, arm, bench)),
        "toolchain": (root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "closure": closure_digest(root, (arm.scope, bench.module)),
    }


def artefact_dir(root: Path, fam: Family, arm: Arm, bench: Bench) -> Path:
    return root / ".lake" / "build" / "tasks" / fam.name / arm.name / bench.bench


def build_one(root: Path, fam: Family, arm: Arm, bench: Bench, force: bool) -> tuple[str, str]:
    """(`built`|`fresh`|`refused: ...`, template path) for one template."""
    if str(root / "grade") not in sys.path:
        sys.path.insert(0, str(root / "grade"))
    import build_template  # ty: ignore[unresolved-import]  # grade/ is put on sys.path above

    out = artefact_dir(root, fam, arm, bench)
    stamp_path = out / "stamp.json"
    stamp = build_stamp(root, fam, arm, bench)
    if not force and (out / "Template.olean").exists() and stamp_path.exists():
        try:
            if json.loads(stamp_path.read_text(encoding="utf-8")) == stamp:
                return "fresh", template_path(fam, arm, bench)
        except json.JSONDecodeError:
            pass
    try:
        build_template.build(root / template_path(fam, arm, bench), out, arm.name)
    except (ValueError, OSError) as e:
        return f"refused: {e}", template_path(fam, arm, bench)
    stamp_path.write_text(json.dumps(stamp, indent=2) + "\n", encoding="utf-8")
    return "built", template_path(fam, arm, bench)


def build_all(root: Path, fam: Family, jobs: int, force: bool) -> int:
    work = tasks_of(root, fam)
    counts: dict[str, int] = {}
    failures: list[str] = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for status, rel in pool.map(lambda ab: build_one(root, fam, ab[0], ab[1], force), work):
            key = status.split(":")[0]
            counts[key] = counts.get(key, 0) + 1
            if key == "refused":
                failures.append(f"{rel}: {status}")
                print(f"REFUSED {rel}: {status}", flush=True)
    print(f"artefacts: {len(work)} templates, " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
    if failures:
        return 1
    text, missing = render_statements(root, fam)
    if text is None:  # cannot happen after a complete build; kept as the rule
        print(f"statements: not written ({len(missing)} artefacts missing or stale)")
        return 1
    path = root / fam.statements
    if not path.exists() or path.read_text(encoding="utf-8") != text:
        path.write_text(text, encoding="utf-8")
        print(f"statements: {fam.statements} written")
    else:
        print(f"statements: {fam.statements} unchanged")
    return 0


# -- frozen statements (committed) ---------------------------------------------

def artefact_fresh(root: Path, fam: Family, arm: Arm, bench: Bench) -> bool:
    out = artefact_dir(root, fam, arm, bench)
    try:
        stamp = json.loads((out / "stamp.json").read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return False
    return (out / "frozen.json").exists() and stamp == build_stamp(root, fam, arm, bench)


def statement_entry(root: Path, fam: Family, arm: Arm, bench: Bench) -> dict[str, object]:
    frozen = json.loads((artefact_dir(root, fam, arm, bench) / "frozen.json").read_text(encoding="utf-8"))
    by_name = {o["name"]: o for o in frozen["offered"]}
    offered: list[dict[str, object]] = []
    for short in bench.offered:  # the manifest's `offered`, in order
        o = by_name.get(f"LHL.Task.{short}")
        if o is None:
            raise GenError(f"{artefact_dir(root, fam, arm, bench)}/frozen.json: no LHL.Task.{short}")
        offered.append({"name": o["name"], "type": o["type"], "type_hash": o["type_hash"]})
    return {"id": f"{fam.name}/{arm.name}/{bench.bench}", "offered": offered, "toolchain": frozen["toolchain"]}


def render_statements(root: Path, fam: Family) -> tuple[str | None, list[str]]:
    """The statements file from the artefacts, or `None` and the templates
    whose artefacts are missing or stale."""
    work = sorted(tasks_of(root, fam), key=lambda ab: (ab[0].name, ab[1].bench))
    missing = [template_path(fam, a, b) for a, b in work if not artefact_fresh(root, fam, a, b)]
    if missing:
        return None, missing
    entries = [statement_entry(root, fam, a, b) for a, b in work]
    return "".join(json.dumps(e, ensure_ascii=False) + "\n" for e in entries), []


def main(argv: Sequence[str] | None = None, family: str | None = None) -> int:
    """The command line; `family` fixes `--family` (the per-family wrappers)."""
    p = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    if family is None:
        p.add_argument("--family", required=True, choices=sorted(FAMILIES))
    p.add_argument("--check", action="store_true", help="verify the committed files, write nothing")
    p.add_argument("--build", action="store_true", help="also build the frozen artefacts")
    p.add_argument("--jobs", type=int, default=2, help=f"parallel template builds (1..{MAX_JOBS})")
    p.add_argument("--force", action="store_true", help="rebuild artefacts even when up to date")
    p.add_argument("--root", type=Path, default=ROOT, help=argparse.SUPPRESS)
    args = p.parse_args(argv)
    if not 1 <= args.jobs <= MAX_JOBS:
        p.error(f"--jobs must be between 1 and {MAX_JOBS}")
    fam = FAMILIES[family if family is not None else args.family]
    root: Path = args.root
    try:
        if args.check:
            stale = stale_files(root, fam)
            text, missing = render_statements(root, fam)
            if text is not None:
                path = root / fam.statements
                if not path.exists() or path.read_text(encoding="utf-8") != text:
                    stale.append(fam.statements)
            for rel in stale:
                print(f"stale: {rel}")
            n = len(expected_files(root, fam)) - 1
            print(f"{fam.name}: {n} templates, manifest" + (", statements" if text is not None else "") + "; "
                  + (f"{len(stale)} stale (run {fam.generator}"
                     + (" --build" if fam.statements in stale else "") + ")" if stale else "up to date"))
            if text is None:
                print(f"statements: not checked (artefacts missing or stale for {len(missing)} of {n} "
                      f"templates; run {fam.generator} --build)")
            return 1 if stale else 0
        changed = write_files(root, fam)
        print(f"{fam.name}: {len(expected_files(root, fam)) - 1} templates, manifest; {len(changed)} files changed")
    except GenError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    if args.build:
        return build_all(root, fam, args.jobs, args.force)
    return 0


if __name__ == "__main__":
    sys.exit(main())
