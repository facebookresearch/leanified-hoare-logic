/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysStandardCopy8GroundB`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysStandardCopy8GroundBWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysStandardCopy8GroundB

def mainBody : Cmd :=
  "a" ::= 0 ;;
  WHILE (V "a" <? 100000) (
    HAVOC "svcomp.nondet.0" ;;
    "svcomp.nondet.0" ::= (V "svcomp.nondet.0" + 2147483648) % 4294967296 - 2147483648 ;;
    "a1"⟦V "a"⟧ ::= V "svcomp.nondet.0" ;;
    HAVOC "svcomp.nondet.1" ;;
    "svcomp.nondet.1" ::= (V "svcomp.nondet.1" + 2147483648) % 4294967296 - 2147483648 ;;
    "a8"⟦V "a"⟧ ::= V "svcomp.nondet.1" ;;
    "a" ::= V "a" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a2"⟦V "i"⟧ ::= A "a1" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a3"⟦V "i"⟧ ::= A "a2" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a4"⟦V "i"⟧ ::= A "a3" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a5"⟦V "i"⟧ ::= A "a4" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a6"⟦V "i"⟧ ::= A "a5" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a7"⟦V "i"⟧ ::= A "a6" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a9"⟦V "i"⟧ ::= A "a7" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 100000) (
    "a9"⟦V "i"⟧ ::= A "a8" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "x" ::= 0 ;;
  WHILE (V "x" <? 100000) (
    ASSERT (A "a1" (V "x") ==? A "a9" (V "x")) ;;
    "x" ::= V "x" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := [("a1", 100000), ("a2", 100000), ("a3", 100000), ("a4", 100000), ("a5", 100000), ("a6", 100000), ("a7", 100000), ("a8", 100000), ("a9", 100000)]
  procs := [("main", proc [] ["svcomp.nondet.0", "svcomp.nondet.1", "a", "i", "x"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysStandardCopy8GroundB
