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
  Textbook benchmark `dutchFlag`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `DutchFlagWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.DutchFlag

/-- Dutch national flag: three-way partition of a `{0,1,2}` array, in place. -/
def mainBody : Cmd :=
  "lo" ::= 0 ;;
  "mid" ::= 0 ;;
  "hi" ::= G "n" - 1 ;;
  WHILE (V "mid" <=? V "hi") (
    IF (A "a" (V "mid") ==? 0) (
      ("t" ::= A "a" (V "lo") ;;
       "a"⟦V "lo"⟧ ::= A "a" (V "mid") ;;
       "a"⟦V "mid"⟧ ::= V "t") ;;
      "lo" ::= V "lo" + 1 ;;
      "mid" ::= V "mid" + 1) (
      IF (A "a" (V "mid") ==? 2) (
        ("t" ::= A "a" (V "mid") ;;
         "a"⟦V "mid"⟧ ::= A "a" (V "hi") ;;
         "a"⟦V "hi"⟧ ::= V "t") ;;
        "hi" ::= V "hi" - 1) (
        "mid" ::= V "mid" + 1)))

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["lo", "mid", "hi", "t"] mainBody)]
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

def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ ∀ x ∈ σ.arr "a", 0 ≤ x ∧ x ≤ 2
  post := fun σ e =>
    let σ' := e.state
    Sorted (σ'.arr "a") ∧ (σ'.arr "a").Perm (σ.arr "a")

end LHL.Bench.Textbook.DutchFlag
