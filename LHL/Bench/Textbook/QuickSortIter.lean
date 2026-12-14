-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  Textbook benchmark `quickSortIter`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `QuickSortIterWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.QuickSortIter

/-- Iterative quicksort: Lomuto partition, pending ranges pushed on an explicit
stack held in the array `stk`. -/
def mainBody : Cmd :=
  "sp" ::= 0 ;;
  WHEN (G "n" >? 1) (
    "stk"⟦0⟧ ::= 0 ;;
    "stk"⟦1⟧ ::= G "n" - 1 ;;
    "sp" ::= 2) ;;
  WHILE (V "sp" >? 0) (
    "hi" ::= A "stk" (V "sp" - 1) ;;
    "lo" ::= A "stk" (V "sp" - 2) ;;
    "sp" ::= V "sp" - 2 ;;
    WHEN (V "lo" <? V "hi") (
      "piv" ::= A "a" (V "hi") ;;
      "s" ::= V "lo" - 1 ;;
      ("q" ::= V "lo" ;;
       WHILE (V "q" <? V "hi") (
         WHEN (A "a" (V "q") <=? V "piv") (
           "s" ::= V "s" + 1 ;;
           "t" ::= A "a" (V "s") ;;
           "a"⟦V "s"⟧ ::= A "a" (V "q") ;;
           "a"⟦V "q"⟧ ::= V "t") ;;
         "q" ::= V "q" + 1)) ;;
      ("t" ::= A "a" (V "s" + 1) ;;
       "a"⟦V "s" + 1⟧ ::= A "a" (V "hi") ;;
       "a"⟦V "hi"⟧ ::= V "t") ;;
      "pp" ::= V "s" + 1 ;;
      "stk"⟦V "sp"⟧ ::= V "lo" ;;
      "stk"⟦V "sp" + 1⟧ ::= V "pp" - 1 ;;
      "sp" ::= V "sp" + 2 ;;
      "stk"⟦V "sp"⟧ ::= V "pp" + 1 ;;
      "stk"⟦V "sp" + 1⟧ ::= V "hi" ;;
      "sp" ::= V "sp" + 2))

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n"), ("stk", 2 * G "n" + 4)]
  procs := [("main", proc [] ["sp", "hi", "lo", "piv", "s", "q", "t", "pp"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

/-- Non-decreasing. -/
def Sorted (xs : List Int) : Prop := xs.Pairwise (· ≤ ·)

/-- Iterative quicksort also needs a stack for pending ranges. -/
def spec : Spec where
  pre := fun σ =>
    LenIs "a" "n" σ ∧ (σ.arr "stk").length = 2 * (σ.gv "n").toNat + 4
  post := fun σ e =>
    let σ' := e.state
    Sorted (σ'.arr "a") ∧ (σ'.arr "a").Perm (σ.arr "a")

end LHL.Bench.Textbook.QuickSortIter
