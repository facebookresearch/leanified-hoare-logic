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
  Textbook benchmark `digitSum`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `DigitSumWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.DigitSum

/-- Sum of the base-10 digits. Result in `s`. -/
def mainBody : Cmd :=
  "v" ::= G "n" ;;
  "s" ::= 0 ;;
  WHILE (V "v" >? 0) (
    "s" ::= V "s" + V "v" % 10 ;;
    "v" ::= V "v" / 10)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["v", "s"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Sum of the base-10 digits, spelled out on the spot. -/
def digitsSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 10 + digitsSum ((n + 1) / 10)
decreasing_by omega

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "s" = Int.ofNat (digitsSum (σ.gv "n").toNat)

end LHL.Bench.Textbook.DigitSum
