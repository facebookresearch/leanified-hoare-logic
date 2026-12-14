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
  Textbook benchmark `fibIter`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `FibIterWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.FibIter

/-- Fibonacci by iteration. On exit `p = F(n-1)` and `c = F(n)`. -/
def mainBody : Cmd :=
  "p" ::= 0 ;;
  "c" ::= 1 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "n") (
    ("t" ::= V "p" + V "c" ;;
     "p" ::= V "c" ;;
     "c" ::= V "t") ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["p", "c", "i", "t"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Fibonacci, spelled out. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => let (a, b) := fibPair n; (b, a + b)

/-- `fib 0 = 0`, `fib 1 = 1`. -/
def fib (n : Nat) : Nat := (fibPair n).1

def spec : Spec where
  pre := fun σ => 1 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    let n := (σ.gv "n").toNat
    σ'.lv "p" = Int.ofNat (fib (n - 1)) ∧ σ'.lv "c" = Int.ofNat (fib n)

end LHL.Bench.Textbook.FibIter
