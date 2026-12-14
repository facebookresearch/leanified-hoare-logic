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
  Textbook benchmark `matElemA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `MatElemAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.MatElemA

/-- Read one cell of a row-major `r × c` matrix, into `v`. -/
def mainBody : Cmd :=
  "v" ::= A "a" (G "i" * G "c" + G "j")

def program : Program where
  ints := ["r", "c", "i", "j"]
  arrays := [("a", G "r" * G "c")]
  procs := [("main", proc [] ["v"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `xs[i]`, with `0` outside the range. Only ever used under a bound. -/
abbrev at! (xs : List Int) (i : Nat) : Int := xs.getD i 0

/-- Reading a matrix stored row-major. -/
abbrev mat (xs : List Int) (cols i j : Nat) : Int := at! xs (i * cols + j)

def spec : Spec where
  pre := fun σ =>
    (σ.arr "a").length = (σ.gv "r" * σ.gv "c").toNat
      ∧ 0 ≤ σ.gv "i" ∧ σ.gv "i" < σ.gv "r"
      ∧ 0 ≤ σ.gv "j" ∧ σ.gv "j" < σ.gv "c"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "v" = mat (σ.arr "a") (σ.gv "c").toNat (σ.gv "i").toNat (σ.gv "j").toNat
      ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.MatElemA
