/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `BvJain5`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `BvJain5Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.BvJain5

def mainBody : Cmd :=
  HAVOC "x" ;;
  HAVOC "y" ;;
  "x" ::= 0 ;;
  "y" ::= 4 ;;
  WHILE (1 !=? 0) (
    "x" ::= V "x" + V "y" ;;
    "y" ::= V "y" + 4 ;;
    ASSERT (V "x" !=? 30)) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x", "y"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.BvJain5
