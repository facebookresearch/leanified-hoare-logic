#!/usr/bin/env python3
"""Generate the clib assembly tests: the per-procedure statements imply the whole program.

    python3 tasks/gen_clib_assembly.py            write LHL/Tests/ClibAssembly/** and LHL/Tests/ClibAssembly.lean
    python3 tasks/gen_clib_assembly.py --check    exit 1 if a committed file is not what would be written

Build and check the tests with `lake build LHL.Tests.ClibAssembly` (each
module prints its theorem's axioms and checks, under `#guard_msgs`, that
they are among `propext`, `Classical.choice`, `Quot.sound`:
`#std_axioms_only`, `LHL/Tests/StdAxioms.lean`).  The tests are
imported by nothing else: no arm scope, not the library root `LHL.lean`.

For every driver `main` of `tasks/clib/procs.json` (bench `<driver>`,
library `<Lib>`) and every arm (opsem, hoare, wp, vcgen), the module
`LHL/Tests/ClibAssembly/<Arm>/<Driver>.lean` holds one theorem
`<driver>_assembly`.  Its hypotheses are exactly the per-procedure task
statements: one `t_<p>` per procedure `p` of the library's contract table
(`LHL/Bench/Clib/<Lib>/Table.lean`, in its order) and `t_main` for the
driver's `main`.  Each hypothesis's text is the statement of the template
`tasks/clib/<arm>/<bench>.lean` (bench `<lib>_<p>` or `<driver>`), copied
from it, so the tests follow the tasks; an opsem template with hypotheses
`(h_q : A) … : B` gives the hypothesis `(h_q : A) → … → B`.  The
conclusion is the whole-program statement: `Holds spec program` (opsem),
the arm's `ok_statement` of `arms/<arm>.json` otherwise.

Proofs (`LHL/Assembly/*.lean`):

* hoare, wp: `LHL.Assembly.<M>.programProvable_of_forall`, with the
  library's table included in the driver's (`table_ext_cons`).
* vcgen: the same, plus equal global slots (`rfl`) and every entry of the
  table defined in the library (`decide`).
* opsem: concrete chaining, callees first (a topological order of the
  call graph of `procs.json`, which must be acyclic): `k_p := t_p k_q …`,
  then `t_main` applied to the `k_q` moved to the driver's table
  (`LHL.Assembly.Opsem.procHolds_ext`).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROCS = Path("tasks") / "clib" / "procs.json"
OUT_DIR = Path("LHL") / "Tests" / "ClibAssembly"
AGGREGATOR = Path("LHL") / "Tests" / "ClibAssembly.lean"
ARMS = ["opsem", "hoare", "wp", "vcgen"]
#: Module directory and Lean namespace component of each arm.
ARM_DIR = {"opsem": "Opsem", "hoare": "Hoare", "wp": "WP", "vcgen": "Vcgen"}
GENERATOR = "tasks/gen_clib_assembly.py"


class GenError(Exception):
    pass


@dataclass
class Statement:
    """A template's `_ok` theorem: its hypotheses `(name, type)` and conclusion."""

    binders: list[tuple[str, str]]
    conclusion: str

    def as_type(self) -> str:
        """The statement as one type: `(h_q : A) → … → B`."""
        return "".join(f"({n} : {t}) → " for n, t in self.binders) + self.conclusion


def squash(text: str) -> str:
    return " ".join(text.split())


def read_statement(root: Path, arm: str, bench: str) -> Statement:
    path = root / "tasks" / "clib" / arm / f"{bench}.lean"
    try:
        src = path.read_text()
    except FileNotFoundError:
        raise GenError(f"{path}: missing template") from None
    m = re.search(r"-- !task @start\ntheorem " + re.escape(bench) + r"_ok(.*?) := by\n  sorry\n-- !task @end",
                  src, re.S)
    if m is None:
        raise GenError(f"{path}: no `{bench}_ok` region of the expected shape")
    body = m.group(1)
    binders: list[tuple[str, str]] = []
    lines = body.split("\n")
    # lines[0] is what follows the theorem name: "" or " :"
    i = 1
    if lines[0].strip() == "":
        while i < len(lines):
            b = re.fullmatch(r"    \((h_\w+) : (.*)\)( :)?", lines[i])
            if b is None:
                raise GenError(f"{path}: unexpected binder line {lines[i]!r}")
            binders.append((b.group(1), b.group(2)))
            i += 1
            if b.group(3):
                break
        else:
            raise GenError(f"{path}: binders never end")
    elif lines[0].strip() != ":":
        raise GenError(f"{path}: unexpected theorem line {lines[0]!r}")
    conclusion = squash("\n".join(lines[i:]))
    if not conclusion:
        raise GenError(f"{path}: empty statement")
    return Statement(binders=binders, conclusion=conclusion)


def table_order(root: Path, lib: str) -> list[str]:
    """The procedure names of `<Lib>.Specs.contractTable`, in order."""
    path = root / "LHL" / "Bench" / "Clib" / lib / "Table.lean"
    src = path.read_text()
    m = re.search(r"def contractTable[^\n]*?: List \(PName × Contract\) :=\n  \[\n(.*?)\n  \]", src, re.S)
    if m is None:
        raise GenError(f"{path}: no contractTable")
    names = re.findall(r'^    \(\("([^"]+)" : PName\), ', m.group(1), re.M)
    if len(names) != len(m.group(1).split("\n")):
        raise GenError(f"{path}: unexpected contractTable entry")
    return names


def topo_order(lib: str, callees: dict[str, list[str]]) -> list[str]:
    """Procedures callees first (only callees with a contract count)."""
    order: list[str] = []
    state: dict[str, int] = {}

    def visit(p: str, path: list[str]) -> None:
        if state.get(p) == 2:
            return
        if state.get(p) == 1:
            raise GenError(f"{lib}: recursive calls {' -> '.join(path + [p])}: no chaining order")
        state[p] = 1
        for q in callees[p]:
            if q in callees:
                visit(q, path + [p])
        state[p] = 2
        order.append(p)

    for p in callees:
        visit(p, [])
    return order


def callee_of(path: str, binder_type: str) -> str:
    m = re.search(r'"([^"]+)"$', binder_type)
    if m is None:
        raise GenError(f"{path}: cannot read the callee of {binder_type!r}")
    return m.group(1)


def ident(proc: str) -> str:
    if not re.fullmatch(r"\w+", proc):
        raise GenError(f"procedure name {proc!r} is not an identifier")
    return proc


HEADER = """\
-- Generated by {generator}; do not edit.
/-
  Assembly test, {arm} arm, driver `{bench}` (library `{lib}`): the
  per-procedure task statements of the library (one hypothesis per entry
  of `{T}`) and the driver's `main` statement
  (`t_main`), copied from `tasks/clib/{arm}/`, imply the whole-program
  statement.  See `LHL/Assembly.lean`.
-/
import LHL.Assembly.{armdir}
import LHL.Bench.ClibMain.{driver}
import LHL.Tests.StdAxioms

set_option linter.unusedVariables false

namespace LHL.Tests.ClibAssembly.{armdir}.{driver}

open LHL LHL.Bench.Clib

theorem {bench}_assembly
"""

FOOTER = """
#print axioms {full}

/-- info: '{full}': standard axioms only -/
#guard_msgs in
#std_axioms_only {full}

end LHL.Tests.ClibAssembly.{armdir}.{driver}
"""


def render(root: Path, arm: str, main: dict, lib_entry: dict) -> str:
    bench: str = main["bench"]
    lib: str = main["lib"]
    driver = bench[:1].upper() + bench[1:]
    param = lib_entry["param"]
    lib_term = f"{lib}.Specs.library" if param is None else f"({lib}.Specs.library {param})"
    table_term = f"{lib}.Specs.contractTable" if param is None else f"({lib}.Specs.contractTable {param})"
    table_const = f"{lib}.Specs.contractTable"
    procs = {p["proc"]: p for p in lib_entry["procs"]}
    order = table_order(root, lib)
    if sorted(order) != sorted(procs):
        raise GenError(f"{lib}: contractTable {sorted(order)} and procs.json {sorted(procs)} differ")
    prefix = lib.lower()
    stmts = {p: read_statement(root, arm, f"{prefix}_{p.lstrip('_')}") for p in order}
    main_stmt = read_statement(root, arm, bench)
    if arm != "opsem":
        for p, s in stmts.items():
            if s.binders or table_term not in s.conclusion or f'"{p}"' not in s.conclusion:
                raise GenError(f"{arm}/{prefix}_{p}: unexpected statement {s.conclusion!r}")
    program = f"LHL.Bench.ClibMain.{driver}.program"
    spec = f"LHL.Bench.ClibMain.{driver}.spec"
    if arm == "opsem":
        conclusion = f"Holds {spec} {program}"
        if main_stmt.conclusion != conclusion:
            raise GenError(f"opsem/{bench}: unexpected conclusion {main_stmt.conclusion!r}")
    else:
        ok = json.loads((root / "arms" / f"{arm}.json").read_text())["ok_statement"]
        conclusion = ok.replace("{spec}", spec).replace("{program}", program)

    out = HEADER.format(generator=GENERATOR, arm=arm, bench=bench, lib=lib, T=table_term,
                        armdir=ARM_DIR[arm], driver=driver)
    hyps = [f"    (t_{ident(p)} : {stmts[p].as_type()})" for p in order]
    hyps.append(f"    (t_main : {main_stmt.as_type()})")
    out += "\n".join(hyps) + " :\n"
    out += f"    {conclusion} := by\n"
    hsub = (f"LHL.Assembly.table_ext_cons (L := {lib_term}) (P := {program}) rfl (by decide)")
    unfold = f"simp only [LHL.Assembly.ForallSpecs, {table_const}]"
    if arm == "opsem":
        callees = {p: procs[p]["callees"] for p in order}
        for p in topo_order(lib, callees):
            path = f"tasks/clib/opsem/{prefix}_{p.lstrip('_')}.lean"
            args = "".join(f" k_{ident(callee_of(path, t))}" for _, t in stmts[p].binders)
            out += f"  have k_{ident(p)} := t_{ident(p)}{args}\n"
        out += f"  have hsub := {hsub}\n"
        path = f"tasks/clib/opsem/{bench}.lean"
        args = "".join(f"\n    (LHL.Assembly.Opsem.procHolds_ext hsub k_{ident(callee_of(path, t))})"
                       for _, t in main_stmt.binders)
        out += f"  exact t_main{args}\n"
    else:
        ts = ", ".join(f"t_{ident(p)}" for p in order)
        out += f"  refine LHL.Assembly.{ARM_DIR[arm]}.programProvable_of_forall (L := {lib_term}) (T := {table_term})\n"
        out += f"    ({hsub})"
        if arm == "vcgen":
            out += f"\n    rfl\n    (by {unfold}; decide)"
        out += f"\n    ?_ t_main\n  {unfold}\n  exact ⟨{ts}, trivial⟩\n"
    full = f"LHL.Tests.ClibAssembly.{ARM_DIR[arm]}.{driver}.{bench}_assembly"
    out += FOOTER.format(full=full, armdir=ARM_DIR[arm], driver=driver)
    return out


def render_all(root: Path) -> dict[Path, str]:
    data = json.loads((root / PROCS).read_text())
    files: dict[Path, str] = {}
    modules: list[str] = []
    for arm in ARMS:
        for main in sorted(data["mains"], key=lambda m: m["bench"]):
            driver = main["bench"][:1].upper() + main["bench"][1:]
            files[OUT_DIR / ARM_DIR[arm] / f"{driver}.lean"] = render(root, arm, main, data["libs"][main["lib"]])
            modules.append(f"LHL.Tests.ClibAssembly.{ARM_DIR[arm]}.{driver}")
    agg = (f"-- Generated by {GENERATOR}; do not edit.\n"
           "/-\n"
           "  The clib assembly tests, one module per driver and arm: the per-procedure\n"
           "  task statements imply the whole-program statement (`LHL/Assembly.lean`).\n"
           "  `lake build LHL.Tests.ClibAssembly`.\n"
           "-/\n")
    agg += "".join(f"import {m}\n" for m in modules)
    files[AGGREGATOR] = agg
    return files


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true", help="exit 1 if a committed file differs")
    args = ap.parse_args(argv)
    try:
        files = render_all(ROOT)
    except GenError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    stale = sorted(p for p in (ROOT / OUT_DIR).rglob("*.lean") if p.relative_to(ROOT) not in files) \
        if (ROOT / OUT_DIR).exists() else []
    if args.check:
        bad = [str(p) for p, text in files.items()
               if not (ROOT / p).exists() or (ROOT / p).read_text() != text]
        bad += [str(p.relative_to(ROOT)) for p in stale]
        for b in bad:
            print(f"differs: {b}", file=sys.stderr)
        if bad:
            print(f"run `python3 {GENERATOR}`", file=sys.stderr)
            return 1
        print(f"{len(files)} files up to date")
        return 0
    for p in stale:
        p.unlink()
    for p, text in files.items():
        (ROOT / p).parent.mkdir(parents=True, exist_ok=True)
        (ROOT / p).write_text(text)
    print(f"wrote {len(files)} files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
