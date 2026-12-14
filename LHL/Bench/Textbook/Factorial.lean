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
  Textbook benchmark `factorial`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `FactorialWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Factorial

/-- Factorial. Result in `f`. -/
def mainBody : Cmd :=
  "f" ::= 1 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "n" + 1) (
    "f" ::= V "f" * V "i" ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["f", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Factorial, spelled out (Lean core has none without Mathlib). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "f" = Int.ofNat (fact (σ.gv "n").toNat)

end LHL.Bench.Textbook.Factorial
