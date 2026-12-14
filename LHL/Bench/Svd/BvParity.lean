/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `BvParity`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `BvParityWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.BvParity

def mainBody : Cmd :=
  HAVOC "v" ;;
  "v" ::= V "v" % 4294967296 ;;
  HAVOC "v1" ;;
  HAVOC "v2" ;;
  HAVOC "parity1" ;;
  HAVOC "parity2" ;;
  "v1" ::= V "v" ;;
  "parity1" ::= 0 ;;
  WHILE (V "v1" !=? 0) (
    IF (V "parity1" ==? 0) ("parity1" ::= 1) ("parity1" ::= 0) ;;
    "v1" ::= BV.band 32 (V "v1") (V "v1" - 1)) ;;
  "v2" ::= V "v" ;;
  "parity2" ::= 0 ;;
  "v2" ::= BV.xor 32 (V "v2") (BV.lshr 32 (V "v2") 1) ;;
  "v2" ::= BV.xor 32 (V "v2") (BV.lshr 32 (V "v2") 2) ;;
  "v2" ::= BV.band 32 (V "v2") 286331153 * 286331153 ;;
  IF (BV.band 32 (BV.lshr 32 (V "v2") 28) 1 ==? 0) ("parity2" ::= 0) ("parity2" ::= 1) ;;
  ASSERT (V "parity1" ==? V "parity2") ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["v", "v1", "v2", "parity1", "parity2"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.BvParity
