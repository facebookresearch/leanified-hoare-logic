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
  Textbook benchmark `binaryInsertionSort`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `BinaryInsertionSortWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.BinaryInsertionSort

/-- Binary insertion sort (WybeCoder Table 3). For each `p`, an upper-bound
binary search over the sorted prefix `a[0..p)` finds the insertion point `lo`
(stable: after every element `≤ key`), then `a[lo..p)` shifts right by one and
`key` goes to `a[lo]`. -/
def mainBody : Cmd :=
  "p" ::= 1 ;;
  WHILE (V "p" <? G "n") (
    ("key" ::= A "a" (V "p") ;;
     "lo" ::= 0 ;;
     "hi" ::= V "p" ;;
     WHILE (V "lo" <? V "hi") (
       "mid" ::= (V "lo" + V "hi") / 2 ;;
       IF (A "a" (V "mid") <=? V "key") ("lo" ::= V "mid" + 1) ("hi" ::= V "mid")) ;;
     "q" ::= V "p" ;;
     WHILE (V "lo" <? V "q") (
       "a"⟦V "q"⟧ ::= A "a" (V "q" - 1) ;;
       "q" ::= V "q" - 1) ;;
     "a"⟦V "lo"⟧ ::= V "key") ;;
    "p" ::= V "p" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["p", "key", "lo", "hi", "mid", "q"] mainBody)]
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

/-- The contract of all ten sorts. `mergeSortBU` and `quickSortIter` also need
their scratch array, and say so in their own specifications below. -/
def spec : Spec where
  pre := LenIs "a" "n"
  post := fun σ e =>
    let σ' := e.state
    Sorted (σ'.arr "a") ∧ (σ'.arr "a").Perm (σ.arr "a")

end LHL.Bench.Textbook.BinaryInsertionSort
