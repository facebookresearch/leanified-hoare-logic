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
  Textbook benchmark `twoSpeeds`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `TwoSpeedsWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.TwoSpeeds

/-- Two counters advancing at different rates. -/
def mainBody : Cmd :=
  "x" ::= 0 ;;
  "y" ::= 0 ;;
  WHILE (V "x" <? G "n") (
    "x" ::= V "x" + 1 ;;
    "y" ::= V "y" + 3)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["x", "y"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "y" = 3 * σ.gv "n"

end LHL.Bench.Textbook.TwoSpeeds
