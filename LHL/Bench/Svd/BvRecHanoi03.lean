/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `BvRecHanoi03`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `BvRecHanoi03Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.BvRecHanoi03

def mainBody : Cmd :=
  HAVOC "n" ;;
  "n" ::= (V "n" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "n" <? 1) (
    G "main.return" ::= 0 ;;
    RET) ;;
  CALL "hanoi" [V "n"] ;;
  "result" ::= G "hanoi.return" ;;
  IF (V "result" + 1 >? 0 &&? V "result" + 1 ==? (BV.shl 32 1 (V "n") + 2147483648) % 4294967296 - 2147483648) (
    G "main.return" ::= 0 ;;
    RET) (
    FAIL)

def hanoiBody : Cmd :=
  WHEN (V "n" ==? 1) (
    G "hanoi.return" ::= 1 ;;
    RET) ;;
  CALL "hanoi" [V "n" - 1] ;;
  "svcomp.call.0" ::= G "hanoi.return" ;;
  G "hanoi.return" ::= 2 * V "svcomp.call.0" + 1

def program : Program where
  ints := ["main.return", "hanoi.return"]
  arrays := []
  procs := [
    ("main", proc [] ["n", "result"] mainBody),
    ("hanoi", proc ["n"] ["svcomp.call.0"] hanoiBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.BvRecHanoi03
