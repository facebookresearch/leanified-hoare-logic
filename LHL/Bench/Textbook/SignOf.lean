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
  Textbook benchmark `signOf`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `SignOfWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.SignOf

/-- Sign, into `s`. -/
def mainBody : Cmd :=
  IF (G "x" <? 0) ("s" ::= -1) (IF (G "x" ==? 0) ("s" ::= 0) ("s" ::= 1))

def program : Program where
  ints := ["x"]
  arrays := []
  procs := [("main", proc [] ["s"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    let σ' := e.state
    (σ.gv "x" < 0 → σ'.lv "s" = -1)
      ∧ (σ.gv "x" = 0 → σ'.lv "s" = 0)
      ∧ (0 < σ.gv "x" → σ'.lv "s" = 1)

end LHL.Bench.Textbook.SignOf
