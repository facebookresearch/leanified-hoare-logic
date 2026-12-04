/-
  SPDX-License-Identifier: BSD-2-Clause

  SV-COMP benchmark `RecAckermann03`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `RecAckermann03Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.RecAckermann03

def mainBody : Cmd :=
  HAVOC "m" ;;
  "m" ::= (V "m" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "m" <? 0 ||? V "m" >? 3) (
    G "main.return" ::= 0 ;;
    RET) ;;
  HAVOC "n" ;;
  "n" ::= (V "n" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "n" <? 0 ||? V "n" >? 23) (
    G "main.return" ::= 0 ;;
    RET) ;;
  CALL "ackermann" [V "m", V "n"] ;;
  "result" ::= G "ackermann.return" ;;
  IF (V "m" !=? 2 ||? V "n" !=? 2 ||? V "result" ==? 7) (
    G "main.return" ::= 0 ;;
    RET) (
    FAIL)

def ackermannBody : Cmd :=
  WHEN (V "m" ==? 0) (
    G "ackermann.return" ::= V "n" + 1 ;;
    RET) ;;
  WHEN (V "n" ==? 0) (
    CALL "ackermann" [V "m" - 1, 1] ;;
    G "ackermann.return" ::= G "ackermann.return" ;;
    RET) ;;
  CALL "ackermann" [V "m", V "n" - 1] ;;
  "svcomp.call.0" ::= G "ackermann.return" ;;
  CALL "ackermann" [V "m" - 1, V "svcomp.call.0"] ;;
  G "ackermann.return" ::= G "ackermann.return"

def program : Program where
  ints := ["main.return", "ackermann.return"]
  arrays := []
  procs := [
    ("main", proc [] ["m", "n", "result"] mainBody),
    ("ackermann", proc ["m", "n"] ["svcomp.call.0"] ackermannBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.RecAckermann03
