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
  A worked example of the wp method: a loop proved in its own lemma and
  used where it stands, then a guarded assertion.

  The program fills the array `a` (of size `n`) with the value of `v`,
  then checks its last cell.  The proof opens the goal
  (`programProvable_of_noSpecs`), proves the loop once
  (`fill_loop : WpD F Γ fillLoop (okOnly P) σ`, by `wp_while`), uses it
  with `WpD.seq_ok`, and steps through the rest (`wp_steps`, `wp_if`),
  closing arithmetic with `wp_arith`.  It imports only the task scope.
-/
import LHL.WP.WPHelpers

namespace LHL.WP.Example

open LHL LHL.WP

/-- The loop: `a[i] := v` for `i` from its value up to `n`. -/
def fillLoop : Cmd :=
  WHILE (V "i" <? G "n") (
    "a"⟦V "i"⟧ ::= G "v" ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n", "v"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["i"] (
    "i" ::= 0 ;;
    fillLoop ;;
    WHEN (0 <? G "n") (ASSERT (A "a" (G "n" - 1) ==? G "v"))))]
  main := "main"

/-- Every cell of `a` holds `v`. -/
def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e => ∀ k : Nat, k < (σ.gv "n").toNat → (e.state.arr "a").getD k 0 = σ.gv "v"

/-- The loop as a lemma: from `i = 0`, it falls through (`okOnly`) into
    a state `τ` with the global scalars unchanged, `a` still of size `n`,
    and every cell of `a` holding `v`.  Its statement has no
    continuation, so it is used wherever the loop stands. -/
theorem fill_loop {F : ProcTable} {Γ : Contracts} (σ : State) (hi : σ.loc "i" = 0)
    (hn : 0 ≤ σ.glob.vars "n") (hlen : (σ.glob.arrs "a").length = (σ.glob.vars "n").toNat) :
    WpD F Γ fillLoop (okOnly fun τ => τ.glob.vars = σ.glob.vars ∧
      (τ.glob.arrs "a").length = (τ.glob.vars "n").toNat ∧
      ∀ k : Nat, k < (τ.glob.vars "n").toNat → (τ.glob.arrs "a")[k]?.getD 0 = τ.glob.vars "v")
      σ := by
  wp_while (fun τ => τ.glob.vars = σ.glob.vars ∧
    (τ.glob.arrs "a").length = (σ.glob.vars "n").toNat ∧
    0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ σ.glob.vars "n" ∧
    ∀ k : Nat, k < (τ.loc "i").toNat → (τ.glob.arrs "a")[k]?.getD 0 = σ.glob.vars "v")
  case init => exact ⟨rfl, hlen, by omega, by omega, fun k hk => by omega⟩
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    intro τ ⟨hg, hl, h0, hin, hk⟩ hb
    wp_eval [hg] at hb
    -- the store's bounds, in the rules' form, then the step
    have hb' : (τ.loc "i").toNat < (τ.glob.arrs "a").length := by omega
    wp_steps [hg, hb']
    -- the invariant on the new state (`wp_eval` reads it through the updates)
    wp_eval [hg]
    refine ⟨hl, by omega, by omega, fun k hk' => ?_⟩
    -- a read after the store: the stored cell, or one below `i`
    split
    · rfl
    · exact hk k (by omega)
  case exit =>
    intro τ ⟨hg, hl, _, hin, hk⟩ hb
    wp_eval [hg] at hb ⊢
    exact ⟨hl, fun k hk' => hk k (by omega)⟩

theorem fill_ok : ProgramProvable spec program := by
  refine programProvable_of_noSpecs ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  have hlen : (σ₀.glob.arrs "a").length = (σ₀.glob.vars "n").toNat :=
    Lib.entry_length hentry rfl rfl
  simp only [spec] at hpre
  wp_step
  -- the loop, by its lemma; `hg`, `hl`, `hk` describe every state it ends in
  refine WpD.seq_ok (fill_loop _ rfl ?_ ?_) fun τ ⟨hg, hl, hk⟩ => ?_
  · wp_arith
  · wp_arith
  wp_if hpos
  · -- the assertion reads `a[n - 1]`: its bounds and value from the lemma
    have h1 := hk _ (by omega : (τ.glob.vars "n" - 1).toNat < (τ.glob.vars "n").toNat)
    wp_steps [hl, h1]
    wp_eval [spec] at hg ⊢
    rw [← hg]; exact hk
  · wp_steps
    wp_eval [spec] at hg ⊢
    rw [← hg]; exact hk

end LHL.WP.Example
