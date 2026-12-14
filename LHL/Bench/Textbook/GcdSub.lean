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
  Textbook benchmark `gcdSub`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `GcdSubWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.GcdSub

/-- Euclid by repeated subtraction. Result in `g`. -/
def mainBody : Cmd :=
  "a" ::= G "x" ;;
  "b" ::= G "y" ;;
  WHILE (V "a" !=? V "b") (
    IF (V "b" <? V "a") ("a" ::= V "a" - V "b") ("b" ::= V "b" - V "a")) ;;
  "g" ::= V "a"

def program : Program where
  ints := ["x", "y"]
  arrays := []
  procs := [("main", proc [] ["a", "b", "g"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `g` is the greatest common divisor of `x` and `y`. -/
def IsGcd (x y g : Int) : Prop :=
  g ∣ x ∧ g ∣ y ∧ ∀ d, d ∣ x → d ∣ y → d ≤ g

def spec : Spec where
  pre := fun σ => 1 ≤ σ.gv "x" ∧ 1 ≤ σ.gv "y"
  post := fun σ e =>
    let σ' := e.state
    IsGcd (σ.gv "x") (σ.gv "y") (σ'.lv "g")

end LHL.Bench.Textbook.GcdSub
