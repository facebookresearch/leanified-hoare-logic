/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysArrayMonotonic`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysArrayMonotonicWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysArrayMonotonic

def mainBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    HAVOC "svcomp.nondet.0" ;;
    "svcomp.nondet.0" ::= (V "svcomp.nondet.0" + 2147483648) % 4294967296 - 2147483648 ;;
    "a"⟦V "i"⟧ ::= V "svcomp.nondet.0" ;;
    WHEN (A "a" (V "i") ==? 10) ("b"⟦V "i"⟧ ::= 20) ;;
    "i" ::= V "i" + 2) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    WHEN (A "a" (V "i") ==? 10) (ASSERT (A "b" (V "i") ==? 20)) ;;
    "i" ::= V "i" + 2)

def program : Program where
  ints := ["main.return"]
  arrays := [("a", 100000), ("b", 100000)]
  procs := [("main", proc [] ["svcomp.nondet.0", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysArrayMonotonic
