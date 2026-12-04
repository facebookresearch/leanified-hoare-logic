/-
  SPDX-License-Identifier: BSD-2-Clause

  SV-COMP benchmark `RecMultCommutative`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `RecMultCommutativeWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.RecMultCommutative

def mainBody : Cmd :=
  HAVOC "m" ;;
  "m" ::= (V "m" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "m" <? 0 ||? V "m" >? 46340) (
    G "main.return" ::= 0 ;;
    RET) ;;
  HAVOC "n" ;;
  "n" ::= (V "n" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "n" <? 0 ||? V "n" >? 46340) (
    G "main.return" ::= 0 ;;
    RET) ;;
  CALL "mult" [V "m", V "n"] ;;
  "res1" ::= G "mult.return" ;;
  CALL "mult" [V "n", V "m"] ;;
  "res2" ::= G "mult.return" ;;
  IF (V "res1" !=? V "res2" &&? V "m" >? 0 &&? V "n" >? 0) (
    FAIL) (
    G "main.return" ::= 0 ;;
    RET)

def multBody : Cmd :=
  WHEN (V "m" <? 0) (
    CALL "mult" [V "n", -V "m"] ;;
    G "mult.return" ::= G "mult.return" ;;
    RET) ;;
  WHEN (V "m" ==? 0) (
    G "mult.return" ::= 0 ;;
    RET) ;;
  CALL "mult" [V "n", V "m" - 1] ;;
  "svcomp.call.0" ::= G "mult.return" ;;
  G "mult.return" ::= V "n" + V "svcomp.call.0"

def program : Program where
  ints := ["main.return", "mult.return"]
  arrays := []
  procs := [
    ("main", proc [] ["m", "n", "res1", "res2"] mainBody),
    ("mult", proc ["n", "m"] ["svcomp.call.0"] multBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.RecMultCommutative
