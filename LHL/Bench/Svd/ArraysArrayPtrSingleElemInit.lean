/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysArrayPtrSingleElemInit`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysArrayPtrSingleElemInitWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysArrayPtrSingleElemInit

def mainBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    HAVOC "q" ;;
    "q" ::= (V "q" + 2147483648) % 4294967296 - 2147483648 ;;
    "a"⟦V "i"⟧ ::= 0 ;;
    WHEN (V "q" ==? 0) (
      "a"⟦V "i"⟧ ::= 1 ;;
      "b"⟦V "i"⟧ ::= V "i" % 2) ;;
    WHEN (A "a" (V "i") !=? 0) (
      IF (A "b" (V "i") ==? 0) ("c"⟦V "i"⟧ ::= 0) ("c"⟦V "i"⟧ ::= 1)) ;;
    "i" ::= V "i" + 1) ;;
  "a"⟦15000⟧ ::= 1 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    WHEN (V "i" ==? 15000) (ASSERT (A "a" (V "i") !=? 1)) ;;
    "i" ::= V "i" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := [("a", 100000), ("b", 100000), ("c", 100000)]
  procs := [("main", proc [] ["i", "q"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysArrayPtrSingleElemInit
