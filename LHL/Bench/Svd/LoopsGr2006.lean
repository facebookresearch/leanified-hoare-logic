/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsGr2006`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsGr2006Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsGr2006

def mainBody : Cmd :=
  HAVOC "x" ;;
  HAVOC "y" ;;
  "x" ::= 0 ;;
  "y" ::= 0 ;;
  "svcomp.brk.0" ::= 0 ;;
  WHILE (V "svcomp.brk.0" ==? 0 &&? 1 !=? 0) (
    IF (V "x" <? 50) ("y" ::= V "y" + 1) ("y" ::= V "y" - 1) ;;
    IF (V "y" <? 0) ("svcomp.brk.0" ::= 1) ("x" ::= V "x" + 1)) ;;
  ASSERT (V "x" ==? 100) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x", "y", "svcomp.brk.0"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsGr2006
