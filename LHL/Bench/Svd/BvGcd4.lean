/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `BvGcd4`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `BvGcd4Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.BvGcd4

def mainBody : Cmd :=
  HAVOC "x" ;;
  HAVOC "y" ;;
  HAVOC "g" ;;
  "x" ::= 63 ;;
  "y" ::= 18 ;;
  CALL "gcd_test" [V "x", V "y"] ;;
  "g" ::= G "gcd_test.return" ;;
  ASSERT (V "x" % V "g" ==? 0) ;;
  ASSERT (V "y" % V "g" ==? 0) ;;
  ASSERT (V "g" ==? 9) ;;
  G "main.return" ::= 0

def gcd_testBody : Cmd :=
  WHEN (V "a" <? 0) ("a" ::= -V "a") ;;
  WHEN (V "b" <? 0) ("b" ::= -V "b") ;;
  WHEN (V "a" ==? 0) (
    G "gcd_test.return" ::= V "b" ;;
    RET) ;;
  WHILE (V "b" !=? 0) (IF (V "b" <? V "a") ("a" ::= V "a" - V "b") ("b" ::= V "b" - V "a")) ;;
  G "gcd_test.return" ::= V "a"

def program : Program where
  ints := ["main.return", "gcd_test.return"]
  arrays := []
  procs := [
    ("main", proc [] ["x", "y", "g"] mainBody),
    ("gcd_test", proc ["a", "b"] [] gcd_testBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.BvGcd4
