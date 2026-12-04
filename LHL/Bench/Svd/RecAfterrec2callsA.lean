/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `RecAfterrec2callsA`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `RecAfterrec2callsAWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.RecAfterrec2callsA

def mainBody : Cmd :=
  CALL "f" [4]

def fBody : Cmd :=
  WHEN (V "n" <? 3) RET ;;
  "n" ::= V "n" - 1 ;;
  CALL "f2" [V "n"] ;;
  FAIL

def f2Body : Cmd :=
  WHEN (V "n" <? 3) RET ;;
  "n" ::= V "n" - 1 ;;
  CALL "f" [V "n"] ;;
  FAIL

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [
    ("main", proc [] [] mainBody),
    ("f", proc ["n"] [] fBody),
    ("f2", proc ["n"] [] f2Body)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.RecAfterrec2callsA
