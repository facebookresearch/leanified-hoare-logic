/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `ArraysCopysome2A`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `ArraysCopysome2AWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.ArraysCopysome2A

def mainBody : Cmd :=
  HAVOC "i" ;;
  "z" ::= 150000 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 200000) (
    HAVOC "svcomp.nondet.0" ;;
    "svcomp.nondet.0" ::= (V "svcomp.nondet.0" + 2147483648) % 4294967296 - 2147483648 ;;
    "a1"⟦V "i"⟧ ::= V "svcomp.nondet.0" ;;
    HAVOC "svcomp.nondet.1" ;;
    "svcomp.nondet.1" ::= (V "svcomp.nondet.1" + 2147483648) % 4294967296 - 2147483648 ;;
    "a2"⟦V "i"⟧ ::= V "svcomp.nondet.1" ;;
    HAVOC "svcomp.nondet.2" ;;
    "svcomp.nondet.2" ::= (V "svcomp.nondet.2" + 2147483648) % 4294967296 - 2147483648 ;;
    "a3"⟦V "i"⟧ ::= V "svcomp.nondet.2" ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 200000) (
    WHEN (V "i" !=? V "z") ("a2"⟦V "i"⟧ ::= A "a1" (V "i")) ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 200000) (
    IF (V "i" !=? V "z") ("a3"⟦V "i"⟧ ::= A "a2" (V "i")) ("a3"⟦V "i"⟧ ::= A "a1" (V "i")) ;;
    "i" ::= V "i" + 1) ;;
  "x" ::= 0 ;;
  WHILE (V "x" <? 200000) (
    ASSERT (A "a2" (V "x") ==? A "a3" (V "x")) ;;
    "x" ::= V "x" + 1) ;;
  G "main.return" ::= 0

def program : Program where
  ints := ["main.return"]
  arrays := [("a1", 200000), ("a2", 200000), ("a3", 200000)]
  procs := [("main", proc [] ["svcomp.nondet.0", "svcomp.nondet.1", "svcomp.nondet.2", "i", "z", "x"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.ArraysCopysome2A
