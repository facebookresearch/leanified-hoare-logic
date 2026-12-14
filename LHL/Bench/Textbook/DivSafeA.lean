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
  Textbook benchmark `divSafeA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `DivSafeAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.DivSafeA

/-- Division behind a guard: `q := x / y`, or `0` when `y = 0`. -/
def mainBody : Cmd :=
  IF (G "y" ==? 0) ("q" ::= 0) ("q" ::= G "x" / G "y")

def program : Program where
  ints := ["x", "y"]
  arrays := []
  procs := [("main", proc [] ["q"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    let σ' := e.state
    (σ.gv "y" = 0 → σ'.lv "q" = 0)
      ∧ (σ.gv "y" ≠ 0 → σ'.lv "q" = σ.gv "x" / σ.gv "y")

end LHL.Bench.Textbook.DivSafeA
