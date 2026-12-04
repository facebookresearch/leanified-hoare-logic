/-
  SPDX-License-Identifier: BSD-2-Clause

  SV-COMP benchmark `LoopsPhases2B`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsPhases2BWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsPhases2B

def mainBody : Cmd :=
  "x" ::= 1 ;;
  HAVOC "y" ;;
  "y" ::= V "y" % 4294967296 ;;
  WHEN (!? (V "y" >? 0)) (
    G "main.return" ::= 0 ;;
    RET) ;;
  WHILE (V "x" <? V "y") (
    IF (V "x" <? V "y" / V "x") ("x" ::= V "x" * V "x") ("x" ::= V "x" + 1)) ;;
  ASSERT (V "x" ==? V "y")

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x", "y"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsPhases2B
