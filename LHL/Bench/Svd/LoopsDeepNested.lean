/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsDeepNested`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsDeepNestedWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsDeepNested

def mainBody : Cmd :=
  HAVOC "a" ;;
  HAVOC "b" ;;
  HAVOC "c" ;;
  HAVOC "d" ;;
  HAVOC "e" ;;
  "uint32_max" ::= 4294967295 ;;
  "a" ::= 0 ;;
  WHILE (V "a" <? V "uint32_max" - 1) (
    "b" ::= 0 ;;
    WHILE (V "b" <? V "uint32_max" - 1) (
      "c" ::= 0 ;;
      WHILE (V "c" <? V "uint32_max" - 1) (
        "d" ::= 0 ;;
        WHILE (V "d" <? V "uint32_max" - 1) (
          "e" ::= 0 ;;
          WHILE (V "e" <? V "uint32_max" - 1) (
            WHEN (V "a" ==? V "b" &&? V "b" ==? V "c" &&? V "c" ==? V "d" &&? V "d" ==? V "e" &&? V "e" ==? V "uint32_max" - 2) (
              FAIL) ;;
            "e" ::= V "e" + 1) ;;
          "d" ::= V "d" + 1) ;;
        "c" ::= V "c" + 1) ;;
      "b" ::= V "b" + 1) ;;
    "a" ::= V "a" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["a", "b", "c", "d", "e", "uint32_max"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsDeepNested
