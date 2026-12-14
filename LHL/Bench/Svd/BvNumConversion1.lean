/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `BvNumConversion1`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `BvNumConversion1Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.BvNumConversion1

def mainBody : Cmd :=
  HAVOC "x" ;;
  HAVOC "y" ;;
  HAVOC "c" ;;
  "x" ::= 37 ;;
  "y" ::= 0 ;;
  "c" ::= 0 ;;
  WHILE (V "c" <? 8) (
    "i" ::= (BV.shl 32 1 (V "c") + 2147483648) % 4294967296 - 2147483648 ;;
    "bit" ::= (BV.band 32 (V "x") (V "i") + 2147483648) % 4294967296 - 2147483648 ;;
    WHEN (V "bit" !=? 0) ("y" ::= V "y" + V "i") ;;
    "c" ::= V "c" + 1) ;;
  ASSERT (V "x" ==? V "y") ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x", "y", "c", "i", "bit"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.BvNumConversion1
