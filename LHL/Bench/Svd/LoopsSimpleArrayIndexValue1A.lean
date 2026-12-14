/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsSimpleArrayIndexValue1A`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsSimpleArrayIndexValue1AWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsSimpleArrayIndexValue1A

def mainBody : Cmd :=
  "index" ::= 0 ;;
  "tmp" ::= 0 ;;
  "svcomp.brk.0" ::= 0 ;;
  WHILE (V "svcomp.brk.0" ==? 0 &&? 1 !=? 0) (
    HAVOC "index" ;;
    "index" ::= V "index" % 4294967296 ;;
    IF (V "index" >=? 10000) (
      "svcomp.brk.0" ::= 1) (
      "array"⟦V "index"⟧ ::= V "index" ;;
      "tmp" ::= V "index")) ;;
  ASSERT (V "tmp" <? 10000 &&? A "array" (V "tmp") ==? V "tmp")

def program : Program where
  ints := ["main.return"]
  arrays := [("array", 10000)]
  procs := [("main", proc [] ["index", "tmp", "svcomp.brk.0"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsSimpleArrayIndexValue1A
