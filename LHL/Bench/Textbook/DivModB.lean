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
  Textbook benchmark `divModB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `DivModBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.DivModB

/-- Division by repeated subtraction. Quotient in `q`, remainder in `r`. -/
def mainBody : Cmd :=
  "q" ::= 0 ;;
  "r" ::= G "x" ;;
  WHILE (G "y" <=? V "r") (
    "r" ::= V "r" - G "y" ;;
    "q" ::= V "q" + 1)

def program : Program where
  ints := ["x", "y"]
  arrays := []
  procs := [("main", proc [] ["q", "r"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "x" ∧ 1 ≤ σ.gv "y"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "q" * σ.gv "y" + σ'.lv "r" = σ.gv "x"
      ∧ 0 ≤ σ'.lv "r" ∧ σ'.lv "r" < σ.gv "y"

end LHL.Bench.Textbook.DivModB
