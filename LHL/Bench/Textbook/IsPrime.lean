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
  Textbook benchmark `isPrime`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `IsPrimeWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.IsPrime

/-- Primality by trial division. Verdict in `p`, a witness divisor in `w`. -/
def mainBody : Cmd :=
  "p" ::= 1 ;;
  "w" ::= 0 ;;
  "d" ::= 2 ;;
  WHILE (V "d" * V "d" <=? G "n") (
    WHEN (G "n" % V "d" ==? 0 &&? V "p" ==? 1) (
      "p" ::= 0 ;;
      "w" ::= V "d") ;;
    "d" ::= V "d" + 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["p", "w", "d"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `k` is a prime. Spelled out rather than imported, so the statement is
self-contained. -/
def Prime (k : Int) : Prop := 2 ≤ k ∧ ∀ d, 1 < d → d < k → ¬ (d ∣ k)

def spec : Spec where
  pre := fun σ => 2 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    (σ'.lv "p" = 1 ↔ Prime (σ.gv "n"))
      ∧ (σ'.lv "p" = 0 →
          2 ≤ σ'.lv "w" ∧ σ'.lv "w" < σ.gv "n" ∧ σ'.lv "w" ∣ σ.gv "n")

end LHL.Bench.Textbook.IsPrime
