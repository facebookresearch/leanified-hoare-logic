/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `RecIdI20O20B`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `RecIdI20O20BWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.RecIdI20O20B

def mainBody : Cmd :=
  "input" ::= 20 ;;
  CALL "id" [V "input"] ;;
  "result" ::= G "id.return" ;;
  WHEN (V "result" !=? 20) FAIL

def idBody : Cmd :=
  WHEN (V "x" ==? 0) (
    G "id.return" ::= 0 ;;
    RET) ;;
  CALL "id" [V "x" - 1] ;;
  "svcomp.call.0" ::= G "id.return" ;;
  G "id.return" ::= V "svcomp.call.0" + 1

def program : Program where
  ints := ["main.return", "id.return"]
  arrays := []
  procs := [
    ("main", proc [] ["input", "result"] mainBody),
    ("id", proc ["x"] ["svcomp.call.0"] idBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.RecIdI20O20B
