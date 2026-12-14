/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsTheatreSquare`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsTheatreSquareWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsTheatreSquare

def mainBody : Cmd :=
  HAVOC "a" ;;
  "a" ::= (V "a" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "n" ;;
  "n" ::= (V "n" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "m" ;;
  "m" ::= (V "m" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "n_stones1" ;;
  HAVOC "n_stones2" ;;
  "n_stones2" ::= (V "n_stones2" + 2147483648) % 4294967296 - 2147483648 ;;
  "n_stones1" ::= V "n_stones2" ;;
  WHEN (V "n" >=? 1 &&? V "m" >=? 1 &&? V "a" >=? 1 &&? V "n" <=? 109 &&? V "m" <=? 109 &&? V "a" <=? 109) (
    CALL "correct_version" [V "n", V "m", V "a"] ;;
    "n_stones1" ::= G "correct_version.return" ;;
    CALL "student_version" [V "n", V "m", V "a"] ;;
    "n_stones2" ::= G "student_version.return") ;;
  ASSERT (V "n_stones1" ==? V "n_stones2") ;;
  G "main.return" ::= 0

def correct_versionBody : Cmd :=
  "i" ::= 0 ;;
  "j" ::= 0 ;;
  "b" ::= 0 ;;
  "l" ::= 0 ;;
  WHILE (V "b" <? V "n") (
    "b" ::= V "b" + V "a" ;;
    "i" ::= V "i" + 1) ;;
  WHILE (V "l" <? V "m") (
    "l" ::= V "l" + V "a" ;;
    "j" ::= V "j" + 1) ;;
  "x" ::= 0 ;;
  "y" ::= 0 ;;
  WHILE (V "x" <? V "i") (
    "y" ::= V "y" + V "j" ;;
    "x" ::= V "x" + 1) ;;
  G "correct_version.return" ::= V "y"

def student_versionBody : Cmd :=
  "i" ::= 0 ;;
  "j" ::= 0 ;;
  "b" ::= 0 ;;
  "l" ::= 0 ;;
  WHILE (V "b" <? V "n") (
    "b" ::= V "b" + V "a" ;;
    "i" ::= V "i" + 1) ;;
  WHILE (V "l" <? V "m") (
    "l" ::= V "l" + V "a" ;;
    "j" ::= V "j" + 1) ;;
  "x" ::= 0 ;;
  "y" ::= 0 ;;
  WHILE (V "x" <? V "i") (
    "y" ::= V "y" + V "j" ;;
    "x" ::= V "x" + 1) ;;
  G "student_version.return" ::= V "y"

def program : Program where
  ints := ["main.return", "correct_version.return", "student_version.return"]
  arrays := []
  procs := [
    ("main", proc [] ["a", "n", "m", "n_stones1", "n_stones2"] mainBody),
    ("correct_version", proc ["n", "m", "a"] ["i", "j", "b", "l", "x", "y"] correct_versionBody),
    ("student_version", proc ["n", "m", "a"] ["i", "j", "b", "l", "x", "y"] student_versionBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsTheatreSquare
