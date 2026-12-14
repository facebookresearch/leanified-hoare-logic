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
  Textbook benchmark `matMul`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `MatMulWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.MatMul

/-- Square matrix product `c := a · b`, all `n × n`. -/
def mainBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    ("j" ::= 0 ;;
     WHILE (V "j" <? G "n") (
       ("acc" ::= 0 ;;
        ("k" ::= 0 ;;
         WHILE (V "k" <? G "n") (
           "acc" ::= V "acc" + A "a" (V "i" * G "n" + V "k") * A "b" (V "k" * G "n" + V "j") ;;
           "k" ::= V "k" + 1)) ;;
        "c"⟦V "i" * G "n" + V "j"⟧ ::= V "acc") ;;
       "j" ::= V "j" + 1)) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n" * G "n"), ("b", G "n" * G "n"), ("c", G "n" * G "n")]
  procs := [("main", proc [] ["i", "j", "acc", "k"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `xs[i]`, with `0` outside the range. Only ever used under a bound. -/
abbrev at! (xs : List Int) (i : Nat) : Int := xs.getD i 0

/-- Reading a matrix stored row-major. -/
abbrev mat (xs : List Int) (cols i j : Nat) : Int := at! xs (i * cols + j)

def spec : Spec where
  pre := fun σ =>
    1 ≤ σ.gv "n"
      ∧ (σ.arr "a").length = (σ.gv "n" * σ.gv "n").toNat
      ∧ (σ.arr "b").length = (σ.gv "n" * σ.gv "n").toNat
      ∧ (σ.arr "c").length = (σ.gv "n" * σ.gv "n").toNat
  post := fun σ e =>
    let σ' := e.state
    let n := (σ.gv "n").toNat
    (σ'.arr "c").length = n * n
      ∧ (∀ i < n, ∀ j < n,
          mat (σ'.arr "c") n i j
            = ((List.range n).map (fun k => mat (σ.arr "a") n i k * mat (σ.arr "b") n k j)).sum)
      ∧ σ'.arr "a" = σ.arr "a" ∧ σ'.arr "b" = σ.arr "b"

end LHL.Bench.Textbook.MatMul
