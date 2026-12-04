/-
  SPDX-License-Identifier: BSD-2-Clause

  SV-COMP benchmark `RecMcCarthy91B`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `RecMcCarthy91BWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.RecMcCarthy91B

def mainBody : Cmd :=
  HAVOC "x" ;;
  "x" ::= (V "x" + 2147483648) % 4294967296 - 2147483648 ;;
  CALL "f91" [V "x"] ;;
  "result" ::= G "f91.return" ;;
  IF (V "result" ==? 91 ||? V "x" >? 101 &&? V "result" ==? V "x" - 10) (
    G "main.return" ::= 0 ;;
    RET) (
    FAIL)

def f91Body : Cmd :=
  IF (V "x" >? 100) (
    G "f91.return" ::= V "x" - 10 ;;
    RET) (
    CALL "f91" [V "x" + 11] ;;
    "svcomp.call.0" ::= G "f91.return" ;;
    CALL "f91" [V "svcomp.call.0"] ;;
    G "f91.return" ::= G "f91.return" ;;
    RET)

def program : Program where
  ints := ["main.return", "f91.return"]
  arrays := []
  procs := [
    ("main", proc [] ["x", "result"] mainBody),
    ("f91", proc ["x"] ["svcomp.call.0"] f91Body)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.RecMcCarthy91B
