/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysStandardCopyInitGround`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysStandardCopyInitGroundWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysStandardCopyInitGround

def mainBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a"⟦V "i"⟧ ::= 42 ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "b"⟦V "i"⟧ ::= A "a" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "x" ::= 0 ;;
  WHILE (V "x" <? 100000) (
    ASSERT (A "b" (V "x") ==? 42) ;;
    "x" ::= V "x" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := [("a", 100000), ("b", 100000)]
  procs := [("main", proc [] ["i", "x"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysStandardCopyInitGround
