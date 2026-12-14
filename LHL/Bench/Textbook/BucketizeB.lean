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
  Textbook benchmark `bucketizeB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `BucketizeBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.BucketizeB

/-- Count how many entries fall in each residue class mod `b`, into `c[0..b)`. -/
def mainBody : Cmd :=
  ("j" ::= 0 ;;
   WHILE (V "j" <? G "b") (
     "c"⟦V "j"⟧ ::= 0 ;;
     "j" ::= V "j" + 1)) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    ("h" ::= A "a" (V "i") % (G "b" - 1) ;;
     "c"⟦V "h"⟧ ::= A "c" (V "h") + 1) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n", "b"]
  arrays := [("a", G "n"), ("c", G "b")]
  procs := [("main", proc [] ["j", "i", "h"] mainBody)]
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
  pre := fun σ =>
    LenIs "a" "n" σ ∧ LenIs "c" "b" σ ∧ 1 ≤ σ.gv "b" ∧ ∀ x ∈ σ.arr "a", 0 ≤ x
  post := fun σ e =>
    let σ' := e.state
    let b := σ.gv "b"
    (σ'.arr "c").length = b.toNat
      ∧ (∀ j < b.toNat,
          at! (σ'.arr "c") j = Int.ofNat ((σ.arr "a").countP (fun x => x % b == Int.ofNat j)))
      ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.BucketizeB
