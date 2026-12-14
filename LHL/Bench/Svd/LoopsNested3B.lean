/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsNested3B`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsNested3BWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsNested3B

def mainBody : Cmd :=
  "x" ::= 0 ;;
  "y" ::= 0 ;;
  "z" ::= 0 ;;
  "w" ::= 0 ;;
  WHILE (V "x" <? 268435455) (
    "y" ::= 0 ;;
    WHILE (V "y" <? 268435455) (
      "z" ::= 0 ;;
      WHILE (V "z" <? 268435455) ("z" ::= V "z" + 1) ;;
      ASSERT (V "z" % 4 !=? 0) ;;
      "y" ::= V "y" + 1) ;;
    ASSERT (V "y" % 2 !=? 0) ;;
    "x" ::= V "x" + 1) ;;
  ASSERT (V "x" % 2 !=? 0) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x", "y", "z", "w"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsNested3B
