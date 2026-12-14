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
  Textbook benchmark `quickSortRec`: program and specification.

  Benchmark program and specification. The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked in
  `QuickSortRecWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.QuickSortRec

/-- Recursive quicksort of `a[lo..hi]` (both ends included): Lomuto partition
around the last entry, then one recursive call per side of the pivot. -/
def qsortBody : Cmd :=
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
    CALL "qsort" [V "lo", V "s"] ;;
    CALL "qsort" [V "s" + 2, V "hi"])

/-- Sorts the whole array, `a[0..n-1]`. -/
def mainBody : Cmd :=
  CALL "qsort" [0, G "n" - 1]

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [
    ("main", proc [] [] mainBody),
    ("qsort", proc ["lo", "hi"] ["piv", "s", "q", "t"] qsortBody)]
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

/-- On exit `a` is sorted and is a permutation of its contents on entry. -/
def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ
  post := fun σ e =>
    let σ' := e.state
    Sorted (σ'.arr "a") ∧ (σ'.arr "a").Perm (σ.arr "a")

end LHL.Bench.Textbook.QuickSortRec
