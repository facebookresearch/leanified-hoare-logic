/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `CfConflictBranch3`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `CfConflictBranch3Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.CfConflictBranch3

def mainBody : Cmd :=
  HAVOC "x" ;;
  "x" ::= (V "x" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "y" ;;
  WHEN (!? (V "x" ==? 1 ||? V "x" ==? 2)) (
    G "main.return" ::= 0 ;;
    RET) ;;
  WHILE (1 !=? 0) (
    "y" ::= 1 ;;
    WHEN (V "x" ==? 1) ("y" ::= 2) ;;
    WHEN (V "x" ==? 2) ("y" ::= V "y" + 1) ;;
    ASSERT (V "y" <=? 2)) ;;
  G "main.return" ::= 0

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

end LHL.Bench.Svd.CfConflictBranch3
