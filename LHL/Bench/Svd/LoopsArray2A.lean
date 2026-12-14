/-
  SPDX-License-Identifier: BSD-2-Clause

  SV-COMP benchmark `LoopsArray2A`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsArray2AWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsArray2A

def mainBody : Cmd :=
  HAVOC "i" ;;
  HAVOC "tmp" ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 2048) (
    HAVOC "svcomp.nondet.0" ;;
    "svcomp.nondet.0" ::= (V "svcomp.nondet.0" + 2147483648) % 4294967296 - 2147483648 ;;
    "A"⟦V "i"⟧ ::= V "svcomp.nondet.0" ;;
    HAVOC "svcomp.nondet.1" ;;
    "svcomp.nondet.1" ::= (V "svcomp.nondet.1" + 2147483648) % 4294967296 - 2147483648 ;;
    "B"⟦V "i"⟧ ::= V "svcomp.nondet.1" ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 2048) (
    "tmp" ::= A "A" (V "i") ;;
    "B"⟦V "i"⟧ ::= V "tmp" ;;
    "i" ::= V "i" + 1) ;;
  ASSERT (A "A" (2048 / 2) !=? A "B" (2048 / 2))

def program : Program where
  ints := ["main.return"]
  arrays := [("A", 2048), ("B", 2048)]
  procs := [("main", proc [] ["svcomp.nondet.0", "svcomp.nondet.1", "i", "tmp"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsArray2A
