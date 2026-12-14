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
  Textbook benchmark `extGcd`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `ExtGcdWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.ExtGcd

/-- Extended Euclid. Result in `g`, Bézout coefficients in `sa`, `ta`. -/
def mainBody : Cmd :=
  "a" ::= G "x" ;;
  "b" ::= G "y" ;;
  "sa" ::= 1 ;;
  "ta" ::= 0 ;;
  "sb" ::= 0 ;;
  "tb" ::= 1 ;;
  WHILE (V "b" !=? 0) (
    "q" ::= V "a" / V "b" ;;
    "r" ::= V "a" - V "q" * V "b" ;;
    "s2" ::= V "sa" - V "q" * V "sb" ;;
    "t2" ::= V "ta" - V "q" * V "tb" ;;
    "a" ::= V "b" ;;
    "b" ::= V "r" ;;
    "sa" ::= V "sb" ;;
    "sb" ::= V "s2" ;;
    "ta" ::= V "tb" ;;
    "tb" ::= V "t2") ;;
  "g" ::= V "a"

def program : Program where
  ints := ["x", "y"]
  arrays := []
  procs := [("main", proc [] ["a", "b", "sa", "ta", "sb", "tb", "q", "r", "s2", "t2", "g"] mainBody)]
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
      ∧ σ'.lv "sa" * σ.gv "x" + σ'.lv "ta" * σ.gv "y" = σ'.lv "g"

end LHL.Bench.Textbook.ExtGcd
