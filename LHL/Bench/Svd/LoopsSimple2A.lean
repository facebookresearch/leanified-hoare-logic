/-
  SPDX-License-Identifier: BSD-2-Clause

  SV-COMP benchmark `LoopsSimple2A`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsSimple2AWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsSimple2A

def mainBody : Cmd :=
  HAVOC "x" ;;
  "x" ::= V "x" % 4294967296 ;;
  WHILE (V "x" <? 268435455) ("x" ::= V "x" + 1) ;;
  ASSERT (V "x" >=? 268435455)

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["x"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsSimple2A
