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
  Textbook benchmark `mulByAdd`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `MulByAddWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.MulByAdd

/-- Multiplication by repeated addition, into `acc`. -/
def mainBody : Cmd :=
  "acc" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "a") (
    "acc" ::= V "acc" + G "b" ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["a", "b"]
  arrays := []
  procs := [("main", proc [] ["acc", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "a" ∧ 0 ≤ σ.gv "b"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "acc" = σ.gv "a" * σ.gv "b"

end LHL.Bench.Textbook.MulByAdd
