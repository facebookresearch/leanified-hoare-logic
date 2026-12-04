/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysStandardSeqInitGround`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysStandardSeqInitGroundWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysStandardSeqInitGround

def mainBody : Cmd :=
  "i" ::= 1 ;;
  "a"⟦0⟧ ::= 7 ;;
  WHILE (V "i" <? 100000) (
    "a"⟦V "i"⟧ ::= A "a" (V "i" - 1) + 1 ;;
    "i" ::= V "i" + 1) ;;
  "x" ::= 1 ;;
  WHILE (V "x" <? 100000) (
    ASSERT (A "a" (V "x" - 1) <=? A "a" (V "x")) ;;
    "x" ::= V "x" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := [("a", 100000)]
  procs := [("main", proc [] ["i", "x"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysStandardSeqInitGround
