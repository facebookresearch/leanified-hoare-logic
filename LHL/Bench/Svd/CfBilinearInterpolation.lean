/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `CfBilinearInterpolation`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `CfBilinearInterpolationWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.CfBilinearInterpolation

def mainBody : Cmd :=
  HAVOC "x0" ;;
  "x0" ::= (V "x0" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "x" ;;
  "x" ::= (V "x" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "x1" ;;
  "x1" ::= (V "x1" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "y0" ;;
  "y0" ::= (V "y0" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "y" ;;
  "y" ::= (V "y" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "y1" ;;
  "y1" ::= (V "y1" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "z00" ;;
  "z00" ::= V "z00" % 4294967296 ;;
  HAVOC "z01" ;;
  "z01" ::= V "z01" % 4294967296 ;;
  HAVOC "z10" ;;
  "z10" ::= V "z10" % 4294967296 ;;
  HAVOC "z11" ;;
  "z11" ::= V "z11" % 4294967296 ;;
  WHEN (V "x" <? V "x0" ||? V "x1" <? V "x" ||? V "y" <? V "y0" ||? V "y1" <? V "y" ||? V "y1" <=? V "y0" ||? V "x1" <=? V "x0") (
    STOP) ;;
  "r" ::= (V "x1" - V "x") * ((V "y1" - V "y") * V "z00" / (V "y1" - V "y0")) / (V "x1" - V "x0") + (V "x" - V "x0") * ((V "y1" - V "y") * V "z01" / (V "y1" - V "y0")) / (V "x1" - V "x0") + (V "x1" - V "x") * ((V "y" - V "y0") * V "z10" / (V "y1" - V "y0")) / (V "x1" - V "x0") + (V "x" - V "x0") * ((V "y" - V "y0") * V "z11" / (V "y1" - V "y0")) / (V "x1" - V "x0") ;;
  ASSERT (V "r" >=? 0 &&? V "r" <=? V "z00" + V "z01" + V "z10" + V "z11") ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x0", "x", "x1", "y0", "y", "y1", "z00", "z01", "z10", "z11", "r"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.CfBilinearInterpolation
