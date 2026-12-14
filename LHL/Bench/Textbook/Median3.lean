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
  Textbook benchmark `median3`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `Median3Wf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Median3

/-- Median of three, into `m`. Three conditional swaps of a size-3 network. -/
def mainBody : Cmd :=
  "u" ::= G "x" ;;
  "v" ::= G "y" ;;
  "w" ::= G "z" ;;
  WHEN (V "v" <? V "u") (
    "t" ::= V "u" ;;
    "u" ::= V "v" ;;
    "v" ::= V "t") ;;
  WHEN (V "w" <? V "v") (
    "t" ::= V "v" ;;
    "v" ::= V "w" ;;
    "w" ::= V "t") ;;
  WHEN (V "v" <? V "u") (
    "t" ::= V "u" ;;
    "u" ::= V "v" ;;
    "v" ::= V "t") ;;
  "m" ::= V "v"

def program : Program where
  ints := ["x", "y", "z"]
  arrays := []
  procs := [("main", proc [] ["u", "v", "w", "t", "m"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Declarative median: the three inputs can be listed as `p ≤ m ≤ q`. -/
def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    let σ' := e.state
    ∃ p q, [p, σ'.lv "m", q].Perm [σ.gv "x", σ.gv "y", σ.gv "z"]
      ∧ p ≤ σ'.lv "m" ∧ σ'.lv "m" ≤ q

end LHL.Bench.Textbook.Median3
