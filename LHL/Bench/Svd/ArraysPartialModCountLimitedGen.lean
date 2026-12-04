/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysPartialModCountLimitedGen`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysPartialModCountLimitedGenWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysPartialModCountLimitedGen

def mainBody : Cmd :=
  G "N" ::= 1000 ;;
  HAVOC "i" ;;
  "j" ::= 0 ;;
  "k" ::= 0 ;;
  HAVOC "lim" ;;
  "lim" ::= (V "lim" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "R" ;;
  "R" ::= V "R" % 4294967296 ;;
  IF (V "R" >? 1 &&? V "R" <? 6) ("svcomp.arg.0" ::= 1) ("svcomp.arg.0" ::= 0) ;;
  CALL "assume_abort_if_not" [V "svcomp.arg.0"] ;;
  IF (V "lim" >? 0 &&? V "lim" <? G "N" / V "R") (
    "svcomp.arg.1" ::= 1) (
    "svcomp.arg.1" ::= 0) ;;
  CALL "assume_abort_if_not" [V "svcomp.arg.1"] ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "N") (
    "a"⟦V "i"⟧ ::= V "i" + 1 ;;
    WHEN (G "N" / V "R" <? V "i" &&? V "k" <? V "lim") ("a"⟦V "i"⟧ ::= V "i" % V "R") ;;
    WHEN (A "a" (V "i") ==? 0) ("k" ::= V "k" + 1) ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "N") (
    WHEN (A "a" (V "i") ==? 0) ("j" ::= V "j" + 1) ;;
    ASSERT (V "j" <=? G "N" * (V "R" - 1) / (V "R" * V "R")) ;;
    "i" ::= V "i" + 1) ;;
  G "main.return" ::= 0

def assume_abort_if_notBody : Cmd :=
  ASSUME (V "cond" !=? 0)

def program : Program where
  ints := ["N", "main.return"]
  arrays := [("a", 1000)]
  procs := [
    ("main", proc [] ["i", "j", "k", "lim", "R", "svcomp.arg.0", "svcomp.arg.1"] mainBody),
    ("assume_abort_if_not", proc ["cond"] [] assume_abort_if_notBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysPartialModCountLimitedGen
