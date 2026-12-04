/-
  SPDX-License-Identifier: BSD-2-Clause

  SV-COMP benchmark `RecFibonacci02`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `RecFibonacci02Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.RecFibonacci02

def mainBody : Cmd :=
  "x" ::= 9 ;;
  CALL "fibonacci" [V "x"] ;;
  "result" ::= G "fibonacci.return" ;;
  IF (V "result" ==? 34) (
    G "main.return" ::= 0 ;;
    RET) (
    FAIL)

def fibonacciBody : Cmd :=
  IF (V "n" <? 1) (
    G "fibonacci.return" ::= 0 ;;
    RET) (
    IF (V "n" ==? 1) (
      G "fibonacci.return" ::= 1 ;;
      RET) (
      CALL "fibonacci" [V "n" - 1] ;;
      "svcomp.call.0" ::= G "fibonacci.return" ;;
      CALL "fibonacci" [V "n" - 2] ;;
      "svcomp.call.1" ::= G "fibonacci.return" ;;
      G "fibonacci.return" ::= V "svcomp.call.0" + V "svcomp.call.1" ;;
      RET))

def program : Program where
  ints := ["main.return", "fibonacci.return"]
  arrays := []
  procs := [
    ("main", proc [] ["x", "result"] mainBody),
    ("fibonacci", proc ["n"] ["svcomp.call.0", "svcomp.call.1"] fibonacciBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.RecFibonacci02
