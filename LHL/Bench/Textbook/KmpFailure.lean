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
  Textbook benchmark `kmpFailure`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `KmpFailureWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.KmpFailure

/-- KMP failure table of `p[0..m)`, into `f`. -/
def mainBody : Cmd :=
  "f"⟦0⟧ ::= 0 ;;
  "kk" ::= 0 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "m") (
    (WHILE (V "kk" >? 0 &&? A "p" (V "kk") !=? A "p" (V "i")) ("kk" ::= A "f" (V "kk" - 1)) ;;
     WHEN (A "p" (V "kk") ==? A "p" (V "i")) ("kk" ::= V "kk" + 1) ;;
     "f"⟦V "i"⟧ ::= V "kk") ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["m"]
  arrays := [("p", G "m"), ("f", G "m")]
  procs := [("main", proc [] ["kk", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

/-- `xs[i]`, with `0` outside the range. Only ever used under a bound. -/
abbrev at! (xs : List Int) (i : Nat) : Int := xs.getD i 0

/-- `L` is a border of `p[0..i]`: a proper prefix that is also a suffix. -/
def Border (p : List Int) (i L : Nat) : Prop :=
  L ≤ i ∧ ∀ j < L, at! p j = at! p (i - L + 1 + j)

def spec : Spec where
  pre := fun σ => LenIs "p" "m" σ ∧ LenIs "f" "m" σ ∧ 1 ≤ σ.gv "m"
  post := fun σ e =>
    let σ' := e.state
    let p := σ.arr "p"; let m := (σ.gv "m").toNat
    (σ'.arr "f").length = m
      ∧ (∀ i < m,
          let L := (at! (σ'.arr "f") i).toNat
          Border p i L ∧ ∀ L', L < L' → L' ≤ i → ¬ Border p i L')
      ∧ σ'.arr "p" = σ.arr "p"

end LHL.Bench.Textbook.KmpFailure
