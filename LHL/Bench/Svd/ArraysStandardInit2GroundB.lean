/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysStandardInit2GroundB`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysStandardInit2GroundBWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysStandardInit2GroundB

def mainBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a"⟦V "i"⟧ ::= 42 ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a"⟦V "i"⟧ ::= 43 ;;
    "i" ::= V "i" + 1) ;;
  "x" ::= 0 ;;
  WHILE (V "x" <? 100000) (
    ASSERT (A "a" (V "x") ==? 42) ;;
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

end LHL.Bench.Svd.ArraysStandardInit2GroundB
