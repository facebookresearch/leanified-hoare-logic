/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `RecId2I5O5B`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `RecId2I5O5BWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.RecId2I5O5B

def mainBody : Cmd :=
  "input" ::= 5 ;;
  CALL "id" [V "input"] ;;
  "result" ::= G "id.return" ;;
  WHEN (V "result" !=? 5) FAIL

def idBody : Cmd :=
  WHEN (V "x" ==? 0) (
    G "id.return" ::= 0 ;;
    RET) ;;
  CALL "id2" [V "x" - 1] ;;
  "svcomp.call.0" ::= G "id2.return" ;;
  G "id.return" ::= V "svcomp.call.0" + 1

def id2Body : Cmd :=
  WHEN (V "x" ==? 0) (
    G "id2.return" ::= 0 ;;
    RET) ;;
  CALL "id" [V "x" - 1] ;;
  "svcomp.call.1" ::= G "id.return" ;;
  G "id2.return" ::= V "svcomp.call.1" + 1

def program : Program where
  ints := ["main.return", "id.return", "id2.return"]
  arrays := []
  procs := [
    ("main", proc [] ["input", "result"] mainBody),
    ("id", proc ["x"] ["svcomp.call.0"] idBody),
    ("id2", proc ["x"] ["svcomp.call.1"] id2Body)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.RecId2I5O5B
