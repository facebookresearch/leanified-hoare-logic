/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsSimpleArrayIndexValue1B`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsSimpleArrayIndexValue1BWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsSimpleArrayIndexValue1B

def mainBody : Cmd :=
  "index" ::= 0 ;;
  WHILE (V "index" <? 1000) (
    "array"⟦V "index"⟧ ::= V "index" % 2 ;;
    "index" ::= V "index" + 1) ;;
  "index" ::= 0 ;;
  WHILE (V "index" <? 1000) (
    IF (V "index" % 2 ==? 0) (
      ASSERT (A "array" (V "index") ==? 0)) (
      ASSERT (A "array" (V "index") !=? 0)) ;;
    "index" ::= V "index" + 1)

def program : Program where
  ints := ["main.return"]
  arrays := [("array", 1000)]
  procs := [("main", proc [] ["index"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsSimpleArrayIndexValue1B
