/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `BvSum02A`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `BvSum02AWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.BvSum02A

def mainBody : Cmd :=
  HAVOC "i" ;;
  HAVOC "n" ;;
  "n" ::= V "n" % 4294967296 ;;
  "sn" ::= 0 ;;
  IF (V "n" <? 4294967296) ("svcomp.arg.0" ::= 1) ("svcomp.arg.0" ::= 0) ;;
  CALL "assume_abort_if_not" [V "svcomp.arg.0"] ;;
  "i" ::= 0 ;;
  WHILE (V "i" <=? V "n") (
    "sn" ::= V "sn" + V "i" ;;
    "i" ::= V "i" + 1) ;;
  "nl" ::= V "n" ;;
  "gauss" ::= V "nl" * (V "nl" + 1) / 2 ;;
  ASSERT (V "sn" ==? V "gauss" ||? V "sn" ==? 0)

def assume_abort_if_notBody : Cmd :=
  ASSUME (V "cond" !=? 0)

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [
    ("main", proc [] ["i", "n", "sn", "svcomp.arg.0", "nl", "gauss"] mainBody),
    ("assume_abort_if_not", proc ["cond"] [] assume_abort_if_notBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.BvSum02A
