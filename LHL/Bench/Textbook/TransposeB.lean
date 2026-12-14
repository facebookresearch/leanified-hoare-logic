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
  Textbook benchmark `transposeB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `TransposeBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.TransposeB

/-- Transpose an `r × c` matrix into `b`. -/
def mainBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? G "r") (
    ("j" ::= 0 ;;
     WHILE (V "j" <? G "c") (
       "b"⟦V "j" * G "c" + V "i"⟧ ::= A "a" (V "i" * G "c" + V "j") ;;
       "j" ::= V "j" + 1)) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["r", "c"]
  arrays := [("a", G "r" * G "c"), ("b", G "r" * G "c")]
  procs := [("main", proc [] ["i", "j"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `xs[i]`, with `0` outside the range. Only ever used under a bound. -/
abbrev at! (xs : List Int) (i : Nat) : Int := xs.getD i 0

/-- Reading a matrix stored row-major. -/
abbrev mat (xs : List Int) (cols i j : Nat) : Int := at! xs (i * cols + j)

def spec : Spec where
  pre := fun σ =>
    1 ≤ σ.gv "r" ∧ 1 ≤ σ.gv "c"
      ∧ 0 ≤ σ.gv "r" * σ.gv "c"
      ∧ (σ.arr "a").length = (σ.gv "r" * σ.gv "c").toNat
      ∧ (σ.arr "b").length = (σ.gv "r" * σ.gv "c").toNat
  post := fun σ e =>
    let σ' := e.state
    let r := (σ.gv "r").toNat; let c := (σ.gv "c").toNat
    (σ'.arr "b").length = r * c
      ∧ (∀ i < r, ∀ j < c, mat (σ'.arr "b") r j i = mat (σ.arr "a") c i j)
      ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.TransposeB
