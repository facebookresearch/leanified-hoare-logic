/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsNested5A`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsNested5AWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsNested5A

def mainBody : Cmd :=
  "x" ::= 0 ;;
  "y" ::= 0 ;;
  "z" ::= 0 ;;
  "w" ::= 0 ;;
  "v" ::= 0 ;;
  "w" ::= 0 ;;
  WHILE (V "w" <? 268435455) (
    "x" ::= 0 ;;
    WHILE (V "x" <? 10) (
      "y" ::= 0 ;;
      WHILE (V "y" <? 10) (
        "z" ::= 0 ;;
        WHILE (V "z" <? 10) (
          "v" ::= 0 ;;
          WHILE (V "v" <? 10) ("v" ::= V "v" + 1) ;;
          ASSERT (V "v" % 4 !=? 0) ;;
          "z" ::= V "z" + 1) ;;
        "y" ::= V "y" + 1) ;;
      "x" ::= V "x" + 1) ;;
    "w" ::= V "w" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x", "y", "z", "w", "v"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsNested5A
