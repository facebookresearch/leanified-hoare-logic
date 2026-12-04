/-
  SPDX-License-Identifier: BSD-2-Clause

  SV-COMP benchmark `RecGcd02`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `RecGcd02Wf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.RecGcd02

def mainBody : Cmd :=
  HAVOC "m" ;;
  "m" ::= (V "m" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "m" <=? 0 ||? V "m" >? 2147483647) (
    G "main.return" ::= 0 ;;
    RET) ;;
  HAVOC "n" ;;
  "n" ::= (V "n" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "n" <=? 0 ||? V "n" >? 2147483647) (
    G "main.return" ::= 0 ;;
    RET) ;;
  WHEN (V "m" >? 0 &&? V "n" >? 0) (
    CALL "gcd" [V "m", V "n"] ;;
    "z" ::= G "gcd.return" ;;
    CALL "divides" [V "z", V "m"] ;;
    "svcomp.call.0" ::= G "divides.return" ;;
    IF (V "svcomp.call.0" ==? 0) (
      FAIL) (
      G "main.return" ::= 0 ;;
      RET))

def gcdBody : Cmd :=
  WHEN (V "y1" <=? 0 ||? V "y2" <=? 0) FAIL ;;
  WHEN (V "y1" ==? V "y2") (
    G "gcd.return" ::= V "y1" ;;
    RET) ;;
  WHEN (V "y2" <? V "y1") (
    CALL "gcd" [V "y1" - V "y2", V "y2"] ;;
    G "gcd.return" ::= G "gcd.return" ;;
    RET) ;;
  CALL "gcd" [V "y1", V "y2" - V "y1"] ;;
  G "gcd.return" ::= G "gcd.return"

def dividesBody : Cmd :=
  WHEN (V "m" ==? 0) (
    G "divides.return" ::= 1 ;;
    RET) ;;
  WHEN (V "m" <? V "n") (
    G "divides.return" ::= 0 ;;
    RET) ;;
  CALL "divides" [V "n", V "m" - V "n"] ;;
  G "divides.return" ::= G "divides.return"

def program : Program where
  ints := ["main.return", "gcd.return", "divides.return"]
  arrays := []
  procs := [
    ("main", proc [] ["svcomp.call.0", "m", "n", "z"] mainBody),
    ("gcd", proc ["y1", "y2"] [] gcdBody),
    ("divides", proc ["n", "m"] [] dividesBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.RecGcd02
