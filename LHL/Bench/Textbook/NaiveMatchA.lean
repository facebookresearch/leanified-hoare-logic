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
  Textbook benchmark `naiveMatchA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `NaiveMatchAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.NaiveMatchA

/-- Naive pattern matching. Index of the first occurrence, or `-1`, into `at`. -/
def mainBody : Cmd :=
  "at" ::= -1 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n" - G "m" + 1) (
    WHEN (V "at" <? 0) (
      "bad" ::= 0 ;;
      ("j" ::= 0 ;;
       WHILE (V "j" <? G "m") (
         WHEN (A "t" (V "i" + V "j") !=? A "p" (V "j")) ("bad" ::= 1) ;;
         "j" ::= V "j" + 1)) ;;
      WHEN (V "bad" ==? 0) ("at" ::= V "i")) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n", "m"]
  arrays := [("t", G "n"), ("p", G "m")]
  procs := [("main", proc [] ["at", "i", "bad", "j"] mainBody)]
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

/-- `p` occurs in `t` at shift `i`. -/
def OccursAt (t p : List Int) (i : Nat) : Prop :=
  i + p.length ≤ t.length ∧ ∀ j < p.length, at! t (i + j) = at! p j

def spec : Spec where
  pre := fun σ => LenIs "t" "n" σ ∧ LenIs "p" "m" σ ∧ 1 ≤ σ.gv "m"
  post := fun σ e =>
    let σ' := e.state
    let t := σ.arr "t"; let p := σ.arr "p"; let i := σ'.lv "at"
    ((i = -1 ∧ ∀ j, ¬ OccursAt t p j)
      ∨ (0 ≤ i ∧ OccursAt t p i.toNat ∧ ∀ j < i.toNat, ¬ OccursAt t p j))
    ∧ σ'.arr "t" = σ.arr "t" ∧ σ'.arr "p" = σ.arr "p"

end LHL.Bench.Textbook.NaiveMatchA
