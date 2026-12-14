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
  Textbook benchmark `kadaneA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `KadaneAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.KadaneA

/-- Kadane's maximum non-empty subarray sum, into `best`. -/
def mainBody : Cmd :=
  "best" ::= A "a" 0 ;;
  "cur" ::= A "a" 0 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "n") (
    (IF (V "cur" + A "a" (V "i") >? A "a" (V "i")) (
       "cur" ::= V "cur" + A "a" (V "i")) (
       "cur" ::= A "a" (V "i")) ;;
     WHEN (V "best" <? V "cur") ("best" ::= V "cur")) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["best", "cur", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

/-- The non-empty contiguous slices of `xs`. -/
def Slice (xs : List Int) (s : Int) : Prop :=
  ∃ i l, 0 < l ∧ i + l ≤ xs.length ∧ s = ((xs.drop i).take l).sum

/-- `b` is the largest sum over non-empty contiguous slices. -/
def IsMaxSlice (xs : List Int) (b : Int) : Prop :=
  Slice xs b ∧ ∀ s, Slice xs s → s ≤ b

def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ 1 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    IsMaxSlice (σ.arr "a") (σ'.lv "best") ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.KadaneA
