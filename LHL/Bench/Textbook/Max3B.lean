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
  Textbook benchmark `max3B`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `Max3BWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Max3B

/-- Largest of three, into `m`. -/
def mainBody : Cmd :=
  "m" ::= G "x" ;;
  WHEN (G "x" <? G "y") ("m" ::= G "y") ;;
  WHEN (G "y" <? G "z") ("m" ::= G "z")

def program : Program where
  ints := ["x", "y", "z"]
  arrays := []
  procs := [("main", proc [] ["m"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `m` is a maximum of `xs`: attained, and an upper bound. -/
def IsMax (xs : List Int) (m : Int) : Prop := m ∈ xs ∧ ∀ x ∈ xs, x ≤ m

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    let σ' := e.state
    IsMax [σ.gv "x", σ.gv "y", σ.gv "z"] (σ'.lv "m")

end LHL.Bench.Textbook.Max3B
