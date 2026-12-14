/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `CfLinearInterpolation2`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `CfLinearInterpolation2Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.CfLinearInterpolation2

def mainBody : Cmd :=
  HAVOC "x" ;;
  "x" ::= (V "x" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "a" ;;
  "a" ::= (V "a" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "b" ;;
  "b" ::= (V "b" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "x" <? V "a") STOP ;;
  WHEN (V "x" - V "a" >? 256) STOP ;;
  "r" ::= (V "x" - V "a") * V "b" / 256 ;;
  IF (V "b" >=? 0) (
    ASSERT (V "r" >=? 0 &&? V "r" <=? V "b")) (
    ASSERT (V "b" <=? V "r" &&? V "r" <=? 0)) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x", "a", "b", "r"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.CfLinearInterpolation2
