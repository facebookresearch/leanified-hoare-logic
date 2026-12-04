/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `RecFibo2calls10A`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `RecFibo2calls10AWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.RecFibo2calls10A

def mainBody : Cmd :=
  "x" ::= 10 ;;
  CALL "fibo1" [V "x"] ;;
  "result" ::= G "fibo1.return" ;;
  WHEN (V "result" !=? 55) FAIL ;;
  G "main.return" ::= 0

def fibo1Body : Cmd :=
  IF (V "n" <? 1) (
    G "fibo1.return" ::= 0 ;;
    RET) (
    IF (V "n" ==? 1) (
      G "fibo1.return" ::= 1 ;;
      RET) (
      CALL "fibo2" [V "n" - 1] ;;
      "svcomp.call.0" ::= G "fibo2.return" ;;
      CALL "fibo2" [V "n" - 2] ;;
      "svcomp.call.1" ::= G "fibo2.return" ;;
      G "fibo1.return" ::= V "svcomp.call.0" + V "svcomp.call.1" ;;
      RET))

def fibo2Body : Cmd :=
  IF (V "n" <? 1) (
    G "fibo2.return" ::= 0 ;;
    RET) (
    IF (V "n" ==? 1) (
      G "fibo2.return" ::= 1 ;;
      RET) (
      CALL "fibo1" [V "n" - 1] ;;
      "svcomp.call.2" ::= G "fibo1.return" ;;
      CALL "fibo1" [V "n" - 2] ;;
      "svcomp.call.3" ::= G "fibo1.return" ;;
      G "fibo2.return" ::= V "svcomp.call.2" + V "svcomp.call.3" ;;
      RET))

def program : Program where
  ints := ["main.return", "fibo1.return", "fibo2.return"]
  arrays := []
  procs := [
    ("main", proc [] ["x", "result"] mainBody),
    ("fibo1", proc ["n"] ["svcomp.call.0", "svcomp.call.1"] fibo1Body),
    ("fibo2", proc ["n"] ["svcomp.call.2", "svcomp.call.3"] fibo2Body)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.RecFibo2calls10A
