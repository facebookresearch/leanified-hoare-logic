/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysSortingBubblesortGroundB`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysSortingBubblesortGroundBWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysSortingBubblesortGroundB

def mainBody : Cmd :=
  "j" ::= 0 ;;
  WHILE (V "j" <? 100000) (
    HAVOC "svcomp.nondet.0" ;;
    "svcomp.nondet.0" ::= (V "svcomp.nondet.0" + 2147483648) % 4294967296 - 2147483648 ;;
    "a"⟦V "j"⟧ ::= V "svcomp.nondet.0" ;;
    "j" ::= V "j" + 1) ;;
  "swapped" ::= 1 ;;
  WHILE (V "swapped" !=? 0) (
    "swapped" ::= 0 ;;
    "i" ::= 1 ;;
    WHILE (V "i" <? 100000) (
      WHEN (A "a" (V "i" - 1) >? A "a" (V "i")) (
        "t" ::= A "a" (V "i") ;;
        "a"⟦V "i"⟧ ::= A "a" (V "i" - 1) ;;
        "a"⟦V "i" - 1⟧ ::= V "t" ;;
        "swapped" ::= 1) ;;
      "i" ::= V "i" + 1)) ;;
  HAVOC "x" ;;
  HAVOC "y" ;;
  "x" ::= 0 ;;
  WHILE (V "x" <? 100000) (
    "y" ::= V "x" + 1 ;;
    WHILE (V "y" <? 100000) (
      ASSERT (A "a" (V "x") <=? A "a" (V "y")) ;;
      "y" ::= V "y" + 1) ;;
    "x" ::= V "x" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := [("a", 100000)]
  procs := [("main", proc [] ["svcomp.nondet.0", "j", "swapped", "i", "t", "x", "y"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysSortingBubblesortGroundB
