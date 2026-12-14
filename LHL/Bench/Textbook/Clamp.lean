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
  Textbook benchmark `clamp`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `ClampWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Clamp

/-- Clamp `x` to `[lo, hi]`, into `r`. -/
def mainBody : Cmd :=
  "r" ::= G "x" ;;
  WHEN (V "r" <? G "lo") ("r" ::= G "lo") ;;
  WHEN (G "hi" <? V "r") ("r" ::= G "hi")

def program : Program where
  ints := ["x", "lo", "hi"]
  arrays := []
  procs := [("main", proc [] ["r"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => σ.gv "lo" ≤ σ.gv "hi"
  post := fun σ e =>
    let σ' := e.state
    σ.gv "lo" ≤ σ'.lv "r" ∧ σ'.lv "r" ≤ σ.gv "hi"
      ∧ (σ.gv "lo" ≤ σ.gv "x" → σ.gv "x" ≤ σ.gv "hi" → σ'.lv "r" = σ.gv "x")

end LHL.Bench.Textbook.Clamp
