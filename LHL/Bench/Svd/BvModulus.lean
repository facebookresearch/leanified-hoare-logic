/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `BvModulus`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `BvModulusWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.BvModulus

def mainBody : Cmd :=
  HAVOC "n" ;;
  "n" ::= V "n" % 4294967296 ;;
  HAVOC "s" ;;
  "s" ::= V "s" % 4294967296 ;;
  HAVOC "d" ;;
  HAVOC "m" ;;
  IF (V "s" <? 31) ("svcomp.arg.0" ::= 1) ("svcomp.arg.0" ::= 0) ;;
  CALL "assume_abort_if_not" [V "svcomp.arg.0"] ;;
  "d" ::= (BV.shl 32 1 (V "s") + 2147483648) % 4294967296 - 2147483648 - 1 ;;
  WHEN (V "d" >? 0) (
    "m" ::= V "n" ;;
    WHILE (V "d" <? V "n") (
      "m" ::= 0 ;;
      WHILE (V "n" >? 0) (
        "m" ::= V "m" + BV.band 32 (V "n") (V "d") ;;
        "n" ::= BV.lshr 32 (V "n") (V "s")) ;;
      "n" ::= V "m") ;;
    WHEN (V "m" ==? V "d") ("m" ::= 0) ;;
    ASSERT (V "m" ==? V "n" % V "d")) ;;
  G "main.return" ::= 0

def assume_abort_if_notBody : Cmd :=
  ASSUME (V "cond" !=? 0)

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [
    ("main", proc [] ["n", "s", "d", "m", "svcomp.arg.0"] mainBody),
    ("assume_abort_if_not", proc ["cond"] [] assume_abort_if_notBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.BvModulus
