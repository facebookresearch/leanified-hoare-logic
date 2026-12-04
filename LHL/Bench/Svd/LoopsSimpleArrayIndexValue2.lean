/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsSimpleArrayIndexValue2`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsSimpleArrayIndexValue2Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsSimpleArrayIndexValue2

def mainBody : Cmd :=
  "index" ::= 0 ;;
  WHILE (V "index" <? 10000) (
    HAVOC "tmp" ;;
    "tmp" ::= V "tmp" % 4294967296 ;;
    IF (V "index" <? V "tmp") ("svcomp.arg.0" ::= 1) ("svcomp.arg.0" ::= 0) ;;
    CALL "assume_abort_if_not" [V "svcomp.arg.0"] ;;
    "array"⟦V "index"⟧ ::= V "tmp" ;;
    "index" ::= V "index" + 1) ;;
  "index" ::= 0 ;;
  WHILE (V "index" <? 10000) (
    ASSERT (A "array" (V "index") >? V "index") ;;
    "index" ::= V "index" + 1)

def assume_abort_if_notBody : Cmd :=
  ASSUME (V "cond" !=? 0)

def program : Program where
  ints := ["main.return"]
  arrays := [("array", 10000)]
  procs := [
    ("main", proc [] ["index", "tmp", "svcomp.arg.0"] mainBody),
    ("assume_abort_if_not", proc ["cond"] [] assume_abort_if_notBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsSimpleArrayIndexValue2
