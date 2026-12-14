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
  Textbook benchmark `twoSumSorted`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `TwoSumSortedWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.TwoSumSorted

/-- Two-sum on a sorted array by converging pointers. `found`, and the pair
`(lo, hi)` when found. -/
def mainBody : Cmd :=
  "lo" ::= 0 ;;
  "hi" ::= G "n" - 1 ;;
  "found" ::= 0 ;;
  WHILE (V "lo" <? V "hi" &&? V "found" ==? 0) (
    "s" ::= A "a" (V "lo") + A "a" (V "hi") ;;
    IF (V "s" ==? G "target") (
      "found" ::= 1) (
      IF (V "s" <? G "target") ("lo" ::= V "lo" + 1) ("hi" ::= V "hi" - 1)))

def program : Program where
  ints := ["n", "target"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["lo", "hi", "found", "s"] mainBody)]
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

/-- `xs[i]`, with `0` outside the range. Only ever used under a bound. -/
abbrev at! (xs : List Int) (i : Nat) : Int := xs.getD i 0

def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ Sorted (σ.arr "a")
  post := fun σ e =>
    let σ' := e.state
    let xs := σ.arr "a"; let t := σ.gv "target"
    ((σ'.lv "found" = 1 ∧ 0 ≤ σ'.lv "lo" ∧ σ'.lv "lo" < σ'.lv "hi"
        ∧ (σ'.lv "hi").toNat < xs.length
        ∧ at! xs (σ'.lv "lo").toNat + at! xs (σ'.lv "hi").toNat = t)
      ∨ (σ'.lv "found" = 0 ∧ ∀ i j, i < j → j < xs.length → at! xs i + at! xs j ≠ t))
    ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.TwoSumSorted
