/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `BvJain1`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `BvJain1Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.BvJain1

def mainBody : Cmd :=
  "y" ::= 1 ;;
  WHILE (1 !=? 0) (
    HAVOC "svcomp.nondet.0" ;;
    "svcomp.nondet.0" ::= V "svcomp.nondet.0" % 4294967296 ;;
    "y" ::= V "y" + 2 * V "svcomp.nondet.0" ;;
    ASSERT (V "y" !=? 0)) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["svcomp.nondet.0", "y"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.BvJain1
