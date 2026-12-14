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
  Textbook benchmark `prefixSums`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `PrefixSumsWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.PrefixSums

/-- Inclusive prefix sums of `a[0..n)` into `p`. -/
def mainBody : Cmd :=
  "p"⟦0⟧ ::= A "a" 0 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "n") (
    "p"⟦V "i"⟧ ::= A "p" (V "i" - 1) + A "a" (V "i") ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n"), ("p", G "n")]
  procs := [("main", proc [] ["i"] mainBody)]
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

def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ LenIs "p" "n" σ ∧ 1 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    let xs := σ.arr "a"
    (σ'.arr "p").length = xs.length
      ∧ (∀ i < xs.length, at! (σ'.arr "p") i = ((xs.take (i + 1)).sum))
      ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.PrefixSums
