/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `CfBranch4`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `CfBranch4Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.CfBranch4

def mainBody : Cmd :=
  "a" ::= 0 ;;
  HAVOC "x" ;;
  "x" ::= (V "x" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "y" ;;
  "y" ::= (V "y" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "svcomp.nondet.0" ;;
  WHEN (V "svcomp.nondet.0" !=? 0) ("svcomp.nondet.0" ::= 1) ;;
  WHILE (V "svcomp.nondet.0" !=? 0) (
    WHEN (V "y" <? V "x") (WHEN (V "x" <? V "y") ("a" ::= 1)) ;;
    ASSERT (V "a" ==? 0) ;;
    HAVOC "svcomp.nondet.0" ;;
    WHEN (V "svcomp.nondet.0" !=? 0) ("svcomp.nondet.0" ::= 1)) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["svcomp.nondet.0", "a", "x", "y"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.CfBranch4
