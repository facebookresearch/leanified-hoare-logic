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
  A worked example of the Hoare method: a loop over an array, heading a
  sequence, proved with `hoare_vcg [I]` (one invariant per loop) and the
  finisher `hoare_arith`.  The file imports only the task scope.
-/

import LHL.Hoare.HoareHelpers

namespace LHL.Hoare.Examples.Loop

open LHL

/-- Doubles every cell of `a[0..n)`, then copies the counter into `r`. -/
def mainBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    A "a" (V "i") ::= A "a" (V "i") + A "a" (V "i") ;;
    "i" ::= V "i" + 1) ;;
  "r" ::= V "i"

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["i", "r"] mainBody)]
  main := "main"

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧ (σ.arr "a").length = (σ.gv "n").toNat
  post := fun σ e =>
    (e.state.arr "a").length = (σ.arr "a").length ∧
    (∀ k : Nat, k < (σ.arr "a").length →
      (e.state.arr "a")[k]?.getD 0 = 2 * (σ.arr "a")[k]?.getD 0) ∧
    e.state.lv "r" = σ.gv "n"

open LHL.Hoare in
theorem program_ok : ProgramProvable spec program := by
  refine programProvable_of_main ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  -- name the entry values: `n` and the initial array `a₀`
  obtain ⟨hn, hlen⟩ := hpre
  generalize ha : σ₀.arr "a" = a₀ at hlen
  -- one invariant per loop, in program order; the goals: the loop's
  -- guard (body or exit), then the entry condition
  hoare_vcg [fun σ => σ.gv "n" = σ₀.gv "n" ∧ 0 ≤ σ.lv "i" ∧ σ.lv "i" ≤ σ.gv "n" ∧
    (σ.arr "a").length = a₀.length ∧
    ∀ k : Nat, k < a₀.length →
      (σ.arr "a")[k]?.getD 0 = if (k : Int) < σ.lv "i" then 2 * a₀[k]?.getD 0 else a₀[k]?.getD 0]
  · intro σ ⟨hn', hi0, hin, hl, hcells⟩
    hoare_simp [spec, ha] at hn' hin hl hcells ⊢
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · -- one iteration: the read and the store are in bounds
      have hk : (σ.loc "i").toNat < a₀.length := by hoare_arith
      hoare_simp [hl, hk, hi0]
      refine ⟨by hoare_arith, by hoare_arith, by hoare_arith, fun k hk' => ?_⟩
      rw [hcells k hk', hcells _ hk]
      split <;> split <;> hoare_arith
    · -- the exit: `i = n`, every cell is doubled
      refine ⟨hl, fun k hk => ?_, by hoare_arith⟩
      rw [hcells k hk]
      split <;> hoare_arith
  · -- the entry state satisfies the invariant (by hand: `intro σ hσ;
    -- subst σ` keeps the name `σ₀`, then `hoare_simp`)
    hoare_arith [ha]

end LHL.Hoare.Examples.Loop
