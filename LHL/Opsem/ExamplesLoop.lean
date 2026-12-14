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
  Opsem reference proof, a loop: `arrayMax` (the maximum of an input
  array).  The invariant is proved by induction on the loop's `BigStep`
  derivation (`maxLoop`); one iteration is inverted in `maxBody_step`.

  In scope: `LHL.Core` and `LHL.Notation` only (the program comes from
  `LHL.Examples.Programs`, which imports nothing else).
  Helper definitions and lemmas are proved here.
-/
import LHL.Examples.Programs

namespace LHL.Opsem.Examples.Loop

open LHL LHL.Examples

attribute [local simp] evalExpr evalBExpr IntCmpOp.apply IntBinOp.apply State.updLocal upd

/-- The loop invariant: globals unchanged, `1 ≤ i ≤ n`, `m` bounds
    `a[0..i)` and is one of its elements. -/
def MaxInv (γ₀ : GlobalState) (a : List Int) (n : Int) (σ : State) : Prop :=
  σ.glob = γ₀ ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  (∀ k (hk : k < a.length), (k : Int) < σ.loc "i" → a[k] ≤ σ.loc "m") ∧
  ∃ k, ∃ hk : k < a.length, a[k] = σ.loc "m"

/-- The loop body. -/
abbrev maxBody : Cmd :=
  WHEN (A "a" (V "i") >? V "m") ("m" ::= A "a" (V "i")) ;; "i" ::= V "i" + 1

section
variable {γ₀ : GlobalState} {a : List Int} {n : Int}

/-- One iteration from the invariant, with `i < n`, cannot fault, falls
    through, and restores the invariant. -/
theorem maxBody_step (hga : γ₀.arrs "a" = a) (hlen : a.length = n.toNat)
    {σ : State} {o : Except Fault Exit} (hI : MaxInv γ₀ a n σ)
    (hlt : σ.loc "i" < n) (h : BigStep arrayMax.table maxBody σ o) :
    ∃ σ', o = .ok (.ok σ') ∧ MaxInv γ₀ a n σ' := by
  obtain ⟨hg, hi1, hin, hle, k₀, hk₀, hk₀m⟩ := hI
  have hiN : (σ.loc "i").toNat < a.length := by omega
  have hread : evalExpr (A "a" (V "i")) σ = .ok a[(σ.loc "i").toNat] := by
    simp [hg, hga, hiN]; omega
  -- the conditional: inversion of `ite`, then of the assignment or `skip`
  have hite : ∀ o, BigStep arrayMax.table
      (WHEN (A "a" (V "i") >? V "m") ("m" ::= A "a" (V "i"))) σ o →
      o = .ok (.ok (if a[(σ.loc "i").toNat] > σ.loc "m"
        then σ.updLocal "m" a[(σ.loc "i").toNat] else σ)) := by
    intro o h
    cases h with
    | ite_err hb => simp only [evalBExpr, hread] at hb; simp at hb
    | ite_true hb h =>
      simp only [evalBExpr, hread] at hb; simp at hb
      cases h with
      | lassign_ok hv => rw [hread] at hv; cases hv; simp [hb]
      | lassign_err hv => rw [hread] at hv; cases hv
    | ite_false hb h =>
      simp only [evalBExpr, hread] at hb; simp at hb
      cases h; simp [Int.not_lt.mpr hb]
  cases h with
  | seq_err h => cases hite _ h
  | seq_ret h => cases hite _ h
  | seq_ok h₁ h₂ =>
    cases hite _ h₁
    cases h₂ with
    | lassign_err h => split at h <;> simp at h
    | lassign_ok hv =>
      refine ⟨_, rfl, ?_⟩
      by_cases hgt : a[(σ.loc "i").toNat] > σ.loc "m"
      · simp only [hgt, ite_true] at hv ⊢
        simp at hv; subst hv
        refine ⟨hg, by simp; omega, by simp; omega, fun k hk hki => ?_, ⟨_, hiN, by simp⟩⟩
        simp at hki ⊢
        by_cases hki' : (k : Int) < σ.loc "i"
        · exact Int.le_of_lt (Int.lt_of_le_of_lt (hle k hk hki') hgt)
        · have : k = (σ.loc "i").toNat := by omega
          subst this; exact Int.le_refl _
      · simp only [hgt, ite_false] at hv ⊢
        simp at hv; subst hv
        refine ⟨hg, by simp; omega, by simp; omega, fun k hk hki => ?_, ⟨k₀, hk₀, by simp [hk₀m]⟩⟩
        simp at hki ⊢
        by_cases hki' : (k : Int) < σ.loc "i"
        · exact hle k hk hki'
        · have : k = (σ.loc "i").toNat := by omega
          subst this; omega

/-- The loop, by induction on its derivation: from the invariant it
    cannot fault, and it ends falling through with the invariant and
    `i ≥ n`. -/
theorem maxLoop (hga : γ₀.arrs "a" = a) (hgn : γ₀.vars "n" = n)
    (hlen : a.length = n.toNat) {σ : State} {o : Except Fault Exit} (hI : MaxInv γ₀ a n σ)
    (h : BigStep arrayMax.table (WHILE (V "i" <? G "n") maxBody) σ o) :
    ∃ σ', o = .ok (.ok σ') ∧ MaxInv γ₀ a n σ' ∧ n ≤ σ'.loc "i" := by
  -- induction on `h` needs a variable command index: generalize it, and
  -- revert the invariant so that the induction hypothesis quantifies it
  generalize hw : WHILE (V "i" <? G "n") maxBody = w at h
  revert hI
  induction h with
  | while_err hb => intro; cases hw; simp at hb
  | while_false hb =>
    intro hI
    cases hw
    simp [hI.1, hgn] at hb
    exact ⟨_, rfl, hI, hb⟩
  | while_true_ok hb hc _ _ ih =>
    intro hI
    cases hw
    simp [hI.1, hgn] at hb
    obtain ⟨σ', he, hI'⟩ := maxBody_step hga hlen hI hb hc
    cases he
    exact ih rfl hI'
  | while_true_ret hb hc =>
    intro hI
    cases hw
    simp [hI.1, hgn] at hb
    obtain ⟨σ', he, -⟩ := maxBody_step hga hlen hI hb hc
    cases he
  | while_true_err hb hc =>
    intro hI
    cases hw
    simp [hI.1, hgn] at hb
    obtain ⟨σ', he, -⟩ := maxBody_step hga hlen hI hb hc
    cases he
  | _ => intro; cases hw   -- the other commands are not a `whileDo`
end

theorem arrayMax_holds : Holds arrayMaxSpec arrayMax := by
  refine ⟨_, rfl, fun σ₀ hentry hpre o ho => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hla : (contents "a").length = (gv "n").toNat := by
    simpa [arrayMax, findSize, evalExpr] using hlen "a"
  simp only [arrayMaxSpec, State.gv] at hpre
  generalize ha : contents "a" = a at hla
  generalize hn : gv "n" = n at hla hpre
  have ha0 : 0 < a.length := by omega
  have hread : evalExpr (A "a" 0) ⟨⟨gv, contents⟩, fun _ => 0⟩ = .ok a[0] := by simp [ha, ha0]
  cases ho with
  | seq_err h => cases h with | lassign_err h => rw [hread] at h; cases h
  | seq_ret h => cases h
  | seq_ok h₁ h₂ =>
  cases h₁ with
  | lassign_ok hv =>
  rw [hread] at hv; cases hv
  cases h₂ with
  | seq_err h => cases h with | lassign_err h => simp at h
  | seq_ret h => cases h
  | seq_ok h₁ h₂ =>
  cases h₁ with
  | lassign_ok hv =>
  simp only [evalExpr, Except.ok.injEq] at hv; subst hv
  have hI : MaxInv ⟨gv, contents⟩ a n
      ((State.updLocal ⟨⟨gv, contents⟩, fun _ => 0⟩ "m" a[0]).updLocal "i" 1) := by
    refine ⟨rfl, by simp, by simp; omega, fun k hk hki => ?_, ⟨0, ha0, by simp⟩⟩
    have : k = 0 := by simp at hki; omega
    subst this; simp
  obtain ⟨σ', rfl, ⟨hg, -, hin, hle, k₀, hk₀, hk₀m⟩, hge⟩ := maxLoop ha hn hla hI h₂
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (by simpa [State.arr, ha] using hv)
    exact hle k hk (by omega)
  · simp only [Exit.state, State.lv, State.arr, ha]
    rw [← hk₀m]; exact List.getElem_mem hk₀
  · simp [Exit.state, State.arr, hg]

end LHL.Opsem.Examples.Loop
