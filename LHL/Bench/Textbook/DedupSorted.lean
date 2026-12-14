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
  Textbook benchmark `dedupSorted`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `DedupSortedWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.DedupSorted

/-- Remove duplicates from a sorted array: `b[0..m)`. -/
def mainBody : Cmd :=
  "m" ::= 1 ;;
  "b"⟦0⟧ ::= A "a" 0 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "n") (
    WHEN (A "a" (V "i") !=? A "b" (V "m" - 1)) (
      "b"⟦V "m"⟧ ::= A "a" (V "i") ;;
      "m" ::= V "m" + 1) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n"), ("b", G "n")]
  procs := [("main", proc [] ["m", "i"] mainBody)]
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

/-- Collapse runs of equal adjacent elements. -/
def dedupAdj : List Int → List Int
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupAdj (y :: rest) else x :: dedupAdj (y :: rest)

def spec : Spec where
  pre := fun σ =>
    LenIs "a" "n" σ ∧ LenIs "b" "n" σ ∧ 1 ≤ σ.gv "n" ∧ Sorted (σ.arr "a")
  post := fun σ e =>
    let σ' := e.state
    let m := (σ'.lv "m").toNat
    0 ≤ σ'.lv "m" ∧ (σ'.arr "b").take m = dedupAdj (σ.arr "a") ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.DedupSorted
