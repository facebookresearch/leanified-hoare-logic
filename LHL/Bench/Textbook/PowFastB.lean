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
  Textbook benchmark `powFastB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `PowFastBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.PowFastB

/-- Binary exponentiation. Result in `r`. -/
def mainBody : Cmd :=
  "r" ::= 1 ;;
  "bb" ::= G "b" ;;
  "ee" ::= G "e" ;;
  WHILE (V "ee" >? 0) (
    WHEN (V "ee" % 2 ==? 1) ("r" ::= V "r" * V "bb") ;;
    "bb" ::= V "bb" * V "bb" ;;
    "ee" ::= V "ee" / 2)

def program : Program where
  ints := ["b", "e"]
  arrays := []
  procs := [("main", proc [] ["r", "bb", "ee"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "e" ∧ 0 ≤ σ.gv "b"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "r" = σ.gv "b" ^ (σ.gv "e").toNat

end LHL.Bench.Textbook.PowFastB
