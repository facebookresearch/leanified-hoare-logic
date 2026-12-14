/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsNestedDelayNd`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsNestedDelayNdWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsNestedDelayNd

def mainBody : Cmd :=
  G "last" ::= 0 ;;
  G "SIZE" ::= 200000 ;;
  HAVOCG "last" ;;
  G "last" ::= (G "last" + 2147483648) % 4294967296 - 2147483648 ;;
  IF (G "last" >? 0) ("svcomp.arg.0" ::= 1) ("svcomp.arg.0" ::= 0) ;;
  CALL "assume_abort_if_not" [V "svcomp.arg.0"] ;;
  "a" ::= 0 ;;
  "b" ::= 0 ;;
  "c" ::= 0 ;;
  "st" ::= 0 ;;
  "d" ::= 0 ;;
  WHILE (1 !=? 0) (
    "st" ::= 1 ;;
    "c" ::= 0 ;;
    WHILE (V "c" <? G "SIZE") (
      WHEN (G "last" <=? V "c") ("st" ::= 0) ;;
      "c" ::= V "c" + 1) ;;
    IF (V "st" ==? 0 &&? V "c" ==? G "last" + 1) (
      "a" ::= V "a" + 3 ;;
      "b" ::= V "b" + 3) (
      "a" ::= V "a" + 2 ;;
      "b" ::= V "b" + 2) ;;
    IF (V "c" ==? G "last" &&? V "st" ==? 0) (
      "a" ::= V "a" + 1) (
      WHEN (V "st" ==? 1 &&? G "last" <? G "SIZE") ("d" ::= V "d" + 1)) ;;
    WHEN (V "d" ==? G "SIZE") (
      "a" ::= 0 ;;
      "b" ::= 1) ;;
    ASSERT (V "a" ==? V "b" &&? V "c" ==? G "SIZE")) ;;
  G "main.return" ::= 0

def assume_abort_if_notBody : Cmd :=
  ASSUME (V "cond" !=? 0)

def program : Program where
  ints := ["last", "SIZE", "main.return"]
  arrays := []
  procs := [
    ("main", proc [] ["svcomp.arg.0", "a", "b", "c", "st", "d"] mainBody),
    ("assume_abort_if_not", proc ["cond"] [] assume_abort_if_notBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsNestedDelayNd
