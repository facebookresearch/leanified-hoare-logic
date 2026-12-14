/-
  SPDX-License-Identifier: Apache-2.0

  SV-COMP benchmark `LoopsApacheEscapeAbsolute`: program and specification.

  Generated from an sv-benchmarks C verification task (`docs/PROVENANCE.md`);
  do not edit.  The task is `Holds spec program`: no run of `main`, from any
  entry state and for any `havoc` values, faults.  Imports only `LHL.Core`
  and `LHL.Notation`; well-formedness is checked in `LoopsApacheEscapeAbsoluteWf.lean`.
  The source program's licence and copyright notice: `NOTICE` (svd).
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Svd.LoopsApacheEscapeAbsolute

def mainBody : Cmd :=
  HAVOC "scheme" ;;
  HAVOC "urilen" ;;
  HAVOC "tokenlen" ;;
  HAVOC "cp" ;;
  HAVOC "c" ;;
  HAVOC "urilen" ;;
  "urilen" ::= (V "urilen" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "tokenlen" ;;
  "tokenlen" ::= (V "tokenlen" + 2147483648) % 4294967296 - 2147483648 ;;
  HAVOC "scheme" ;;
  "scheme" ::= (V "scheme" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (!? (V "urilen" <=? 1000000 &&? V "urilen" >=? -1000000)) (
    G "main.return" ::= 0 ;;
    RET) ;;
  WHEN (!? (V "tokenlen" <=? 1000000 &&? V "tokenlen" >=? -1000000)) (
    G "main.return" ::= 0 ;;
    RET) ;;
  WHEN (!? (V "scheme" <=? 1000000 &&? V "scheme" >=? -1000000)) (
    G "main.return" ::= 0 ;;
    RET) ;;
  IF (V "urilen" >? 0) (
    SKIP) (
    G "main.return" ::= 0 ;;
    RET) ;;
  IF (V "tokenlen" >? 0) (
    SKIP) (
    G "main.return" ::= 0 ;;
    RET) ;;
  IF (V "scheme" >=? 0) (
    SKIP) (
    G "main.return" ::= 0 ;;
    RET) ;;
  WHEN (V "scheme" ==? 0 ||? V "urilen" - 1 <? V "scheme") (
    G "main.return" ::= 0 ;;
    RET) ;;
  "cp" ::= V "scheme" ;;
  ASSERT (V "cp" - 1 <? V "urilen") ;;
  ASSERT (V "cp" - 1 >=? 0) ;;
  HAVOC "svcomp.nondet.0" ;;
  "svcomp.nondet.0" ::= (V "svcomp.nondet.0" + 2147483648) % 4294967296 - 2147483648 ;;
  WHEN (V "svcomp.nondet.0" !=? 0) (
    ASSERT (V "cp" <? V "urilen") ;;
    ASSERT (V "cp" >=? 0) ;;
    "svcomp.brk.0" ::= 0 ;;
    WHILE (V "svcomp.brk.0" ==? 0 &&? V "cp" !=? V "urilen" - 1) (
      HAVOC "svcomp.nondet.1" ;;
      "svcomp.nondet.1" ::= (V "svcomp.nondet.1" + 2147483648) % 4294967296 - 2147483648 ;;
      IF (V "svcomp.nondet.1" !=? 0) (
        "svcomp.brk.0" ::= 1) (
        ASSERT (V "cp" <? V "urilen") ;;
        ASSERT (V "cp" >=? 0) ;;
        "cp" ::= V "cp" + 1)) ;;
    ASSERT (V "cp" <? V "urilen") ;;
    ASSERT (V "cp" >=? 0) ;;
    WHEN (V "cp" ==? V "urilen" - 1) (
      G "main.return" ::= 0 ;;
      RET) ;;
    ASSERT (V "cp" + 1 <? V "urilen") ;;
    ASSERT (V "cp" + 1 >=? 0) ;;
    WHEN (V "cp" + 1 ==? V "urilen" - 1) (
      G "main.return" ::= 0 ;;
      RET) ;;
    "cp" ::= V "cp" + 1 ;;
    "scheme" ::= V "cp" ;;
    HAVOC "svcomp.nondet.2" ;;
    "svcomp.nondet.2" ::= (V "svcomp.nondet.2" + 2147483648) % 4294967296 - 2147483648 ;;
    WHEN (V "svcomp.nondet.2" !=? 0) (
      "c" ::= 0 ;;
      ASSERT (V "cp" <? V "urilen") ;;
      ASSERT (V "cp" >=? 0) ;;
      WHILE (V "cp" !=? V "urilen" - 1 &&? V "c" <? V "tokenlen" - 1) (
        ASSERT (V "cp" <? V "urilen") ;;
        ASSERT (V "cp" >=? 0) ;;
        HAVOC "svcomp.nondet.3" ;;
        "svcomp.nondet.3" ::= (V "svcomp.nondet.3" + 2147483648) % 4294967296 - 2147483648 ;;
        WHEN (V "svcomp.nondet.3" !=? 0) (
          "c" ::= V "c" + 1 ;;
          ASSERT (V "c" <? V "tokenlen") ;;
          ASSERT (V "c" >=? 0) ;;
          ASSERT (V "cp" <? V "urilen") ;;
          ASSERT (V "cp" >=? 0)) ;;
        "cp" ::= V "cp" + 1) ;;
      G "main.return" ::= 0 ;;
      RET)) ;;
  G "main.return" ::= 0 ;;
  RET

def program : Program where
  ints := ["main.return"]
  arrays := []
  procs := [("main", proc [] ["svcomp.nondet.0", "svcomp.nondet.1", "svcomp.nondet.2", "svcomp.nondet.3", "scheme", "urilen", "tokenlen", "cp", "c", "svcomp.brk.0"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Assertion safety: no precondition and no postcondition, so
`Holds spec program` says that no execution of `main` faults (a failed
`assert`, a division by zero, an out-of-bounds access, ...). -/
def spec : Spec where
  pre := fun _ => True
  post := fun _ _ => True

end LHL.Bench.Svd.LoopsApacheEscapeAbsolute
