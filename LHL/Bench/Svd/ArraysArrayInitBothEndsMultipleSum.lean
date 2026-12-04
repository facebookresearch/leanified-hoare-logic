/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysArrayInitBothEndsMultipleSum`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysArrayInitBothEndsMultipleSumWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysArrayInitBothEndsMultipleSum

def mainBody : Cmd :=
  G "N" ::= 100000 ;;
  HAVOC "i" ;;
  "sum" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "N") (
    "a"⟦V "i"⟧ ::= V "i" ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "N") (
    "b"⟦G "N" - V "i" - 1⟧ ::= V "i" ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "N") (
    "sum" ::= V "sum" + (A "a" (V "i") - A "b" (G "N" - V "i" - 1)) ;;
    "i" ::= V "i" + 1) ;;
  ASSERT (V "sum" ==? 0) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["N", "main.return"]
  arrays := [("a", 100000), ("b", 100000)]
  procs := [("main", proc [] ["i", "sum"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysArrayInitBothEndsMultipleSum
