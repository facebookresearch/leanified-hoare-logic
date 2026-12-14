/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `CfConflictBranch5`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `CfConflictBranch5Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.CfConflictBranch5

def mainBody : Cmd :=
  G "SIZE" ::= 200000 ;;
  "a" ::= 0 ;;
  "c" ::= 0 ;;
  "d" ::= 0 ;;
  "e" ::= 0 ;;
  "st" ::= 0 ;;
  WHILE (V "c" <? G "SIZE") (
    WHEN (G "SIZE" <=? V "c") ("st" ::= 1) ;;
    WHEN (V "c" <? G "SIZE" &&? V "st" ==? 1) ("a" ::= 1) ;;
    WHEN (V "a" ==? 1) ("d" ::= 1) ;;
    WHEN (V "d" ==? 1) ("e" ::= 1) ;;
    "c" ::= V "c" + 1 ;;
    ASSERT (V "e" ==? 0)) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["SIZE", "main.return"]
  arrays := []
  procs := [("main", proc [] ["a", "c", "d", "e", "st"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.CfConflictBranch5
