/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `BvGcd1`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `BvGcd1Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.BvGcd1

def mainBody : Cmd :=
  HAVOC "x" ;;
  "x" ::= (V "x" + 128) % 256 - 128 ;;
  HAVOC "y" ;;
  "y" ::= (V "y" + 128) % 256 - 128 ;;
  HAVOC "g" ;;
  WHEN (V "y" >? 0 &&? V "x" % V "y" ==? 0) (
    CALL "gcd_test" [V "x", V "y"] ;;
    "g" ::= G "gcd_test.return" ;;
    ASSERT (V "g" ==? V "y")) ;;
  G "main.return" ::= 0

def gcd_testBody : Cmd :=
  HAVOC "t" ;;
  WHEN (V "a" <? 0) ("a" ::= -V "a") ;;
  WHEN (V "b" <? 0) ("b" ::= -V "b") ;;
  WHILE (V "b" !=? 0) (
    "t" ::= V "b" ;;
    "b" ::= V "a" % V "b" ;;
    "a" ::= V "t") ;;
  G "gcd_test.return" ::= V "a"

def program : Program where
  ints := ["main.return", "gcd_test.return"]
  arrays := []
  procs := [
    ("main", proc [] ["x", "y", "g"] mainBody),
    ("gcd_test", proc ["a", "b"] ["t"] gcd_testBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.BvGcd1
