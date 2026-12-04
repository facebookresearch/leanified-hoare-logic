/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysArrayInitVarPlusInd3`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysArrayInitVarPlusInd3Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysArrayInitVarPlusInd3

def mainBody : Cmd :=
  G "N" ::= 100000 ;;
  HAVOC "i" ;;
  "j" ::= 0 ;;
  "i" ::= 0 ;;
  "svcomp.brk.0" ::= 0 ;;
  WHILE (V "svcomp.brk.0" ==? 0 &&? V "i" <? G "N") (
    HAVOC "x" ;;
    "x" ::= (V "x" + 2147483648) % 4294967296 - 2147483648 ;;
    IF (V "x" !=? 0) (
      "svcomp.brk.0" ::= 1) (
      "a"⟦V "i"⟧ ::= V "j" ;;
      "j" ::= V "j" - V "i" ;;
      "i" ::= V "i" + 1)) ;;
  "k" ::= 4 ;;
  WHILE (V "k" <? V "i") (
    ASSERT (A "a" (V "k") <=? 0) ;;
    "k" ::= V "k" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["N", "main.return"]
  arrays := [("a", 100000)]
  procs := [("main", proc [] ["i", "j", "svcomp.brk.0", "x", "k"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysArrayInitVarPlusInd3
