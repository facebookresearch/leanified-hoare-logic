/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysArrayMulInit`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysArrayMulInitWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysArrayMulInit

def mainBody : Cmd :=
  HAVOC "k" ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a"⟦V "i"⟧ ::= V "i" ;;
    "b"⟦V "i"⟧ ::= V "i" ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    HAVOC "svcomp.nondet.0" ;;
    "svcomp.nondet.0" ::= (V "svcomp.nondet.0" + 32768) % 65536 - 32768 ;;
    WHEN (V "svcomp.nondet.0" !=? 0) (
      HAVOC "k" ;;
      "k" ::= (V "k" + 32768) % 65536 - 32768 ;;
      "a"⟦V "i"⟧ ::= V "k" ;;
      "b"⟦V "i"⟧ ::= V "k" * V "k") ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    ASSERT (A "a" (V "i") ==? A "b" (V "i") ||? A "b" (V "i") ==? A "a" (V "i") * A "a" (V "i")) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["main.return"]
  arrays := [("a", 100000), ("b", 100000)]
  procs := [("main", proc [] ["svcomp.nondet.0", "k", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysArrayMulInit
