/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `CfConflictBranch2`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `CfConflictBranch2Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.CfConflictBranch2

def mainBody : Cmd :=
  G "SIZE" ::= 200000000 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "SIZE") (
    HAVOC "x" ;;
    "x" ::= (V "x" + 2147483648) % 4294967296 - 2147483648 ;;
    HAVOC "y" ;;
    "y" ::= (V "y" + 2147483648) % 4294967296 - 2147483648 ;;
    WHEN (V "y" <? V "x") ("i" ::= V "i" - 1) ;;
    WHEN (V "x" <? V "y") ("i" ::= V "i" - 1) ;;
    "i" ::= V "i" + 1 ;;
    ASSERT (V "i" >=? 0)) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["SIZE", "main.return"]
  arrays := []
  procs := [("main", proc [] ["i", "x", "y"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.CfConflictBranch2
