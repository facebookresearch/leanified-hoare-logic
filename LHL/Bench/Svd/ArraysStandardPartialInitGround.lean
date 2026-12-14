/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysStandardPartialInitGround`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysStandardPartialInitGroundWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysStandardPartialInitGround

def mainBody : Cmd :=
  HAVOC "i" ;;
  "j" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    HAVOC "svcomp.nondet.0" ;;
    "svcomp.nondet.0" ::= (V "svcomp.nondet.0" + 2147483648) % 4294967296 - 2147483648 ;;
    "A"⟦V "i"⟧ ::= V "svcomp.nondet.0" ;;
    HAVOC "svcomp.nondet.1" ;;
    "svcomp.nondet.1" ::= (V "svcomp.nondet.1" + 2147483648) % 4294967296 - 2147483648 ;;
    "B"⟦V "i"⟧ ::= V "svcomp.nondet.1" ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    WHEN (A "A" (V "i") ==? A "B" (V "i")) (
      "C"⟦V "j"⟧ ::= V "i" ;;
      "j" ::= V "j" + 1) ;;
    "i" ::= V "i" + 1) ;;
  "x" ::= 0 ;;
  WHILE (V "x" <? V "j") (
    ASSERT (A "C" (V "x") <=? V "x" + V "i" - V "j") ;;
    "x" ::= V "x" + 1) ;;
  "x" ::= 0 ;;
  WHILE (V "x" <? V "j") (
    ASSERT (V "x" <=? A "C" (V "x")) ;;
    "x" ::= V "x" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := [("A", 100000), ("B", 100000), ("C", 100000)]
  procs := [("main", proc [] ["svcomp.nondet.0", "svcomp.nondet.1", "i", "j", "x"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysStandardPartialInitGround
