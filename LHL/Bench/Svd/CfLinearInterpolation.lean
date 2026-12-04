/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `CfLinearInterpolation`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `CfLinearInterpolationWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.CfLinearInterpolation

def mainBody : Cmd :=
  HAVOC "x0" ;;
  "x0" ::= (V "x0" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "x" ;;
  "x" ::= (V "x" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "x1" ;;
  "x1" ::= (V "x1" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "y0" ;;
  "y0" ::= (V "y0" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "y1" ;;
  "y1" ::= (V "y1" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "x" <? V "x0" ||? V "x1" <? V "x" ||? V "x1" <=? V "x0" ||? V "y1" <? V "y0") STOP ;;
  "r" ::= V "y0" + (V "x" - V "x0") * (V "y1" - V "y0") / (V "x1" - V "x0") ;;
  ASSERT (V "y0" <=? V "r" &&? V "r" <=? V "y1") ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x0", "x", "x1", "y0", "y1", "r"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.CfLinearInterpolation
