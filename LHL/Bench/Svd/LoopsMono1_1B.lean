/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsMono1_1B`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsMono1_1BWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsMono1_1B

def mainBody : Cmd :=
  "x" ::= 0 ;;
  WHILE (V "x" <? 100000000) (
    IF (V "x" <? 10000000) ("x" ::= V "x" + 1) ("x" ::= V "x" + 2)) ;;
  ASSERT (V "x" ==? 100000001)

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsMono1_1B
