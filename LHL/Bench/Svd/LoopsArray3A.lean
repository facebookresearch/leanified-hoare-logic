/-
  SPDX-License-Identifier: BSD-2-Clause

  SV-COMP benchmark `LoopsArray3A`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsArray3AWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsArray3A

def mainBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? 1024) (
    HAVOC "svcomp.nondet.0" ;;
    "svcomp.nondet.0" ::= (V "svcomp.nondet.0" + 2147483648) % 4294967296 - 2147483648 ;;
    "A"⟦V "i"⟧ ::= V "svcomp.nondet.0" ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  "svcomp.brk.0" ::= 0 ;;
  WHILE (V "svcomp.brk.0" ==? 0 &&? A "A" (V "i") !=? 0) (
    IF (1024 - 1 <=? V "i") ("svcomp.brk.0" ::= 1) ("i" ::= V "i" + 1)) ;;
  ASSERT (V "i" <=? 1024)

def program : Program where
  ints := ["main.return"]
  arrays := [("A", 1024)]
  procs := [("main", proc [] ["svcomp.nondet.0", "i", "svcomp.brk.0"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsArray3A
