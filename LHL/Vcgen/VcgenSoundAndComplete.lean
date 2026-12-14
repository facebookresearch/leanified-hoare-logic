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
  The metatheory of the vcgen method (untrusted; nothing beyond
  `LHL.Core` is assumed; no well-formedness hypothesis).  Not given in
  tasks: no task template's import closure contains this file.

  * `programProvable_iff_holds`: a program has a vcgen proof
    (`ProgramProvable`, `LHL/Vcgen/Vcgen.lean`) iff it holds.
  * Soundness: `holds_of_mainVC`, `holds_of_vc`, `procHolds_of_vc`, from
    `vc_sound` (the conditions of an annotated command give `Safe` for
    its erasure, under a valid contract table), proved by induction on
    the big-step derivation.
  * Relative completeness: `holds_iff_main`, `holds_iff`,
    `procHolds_iff`, `triple_iff`, from `vc_complete` (under the exact
    contracts, `Safe` implies the conditions of the weakest annotation).

  Sections:
  1. The reference generator `vc`: the conditions without joins, cuts or
     labels (it copies the continuation into both branches of a
     conditional), the one the proofs go through.
  2. `vcj` against `vc`: `vcj_sound` (`vcj` implies `vc`), `vcj_complete`
     (the converse on cut-free commands), through `vc_decomp`.
  3. Soundness, under a valid table, or a discharged one (where `Safe`
     may stand in for a body's conditions: exact contracts, or contracts
     proved by another method).
  4. Frames on the join relation: the slots a command does not write
     keep their value along every step `rel` admits (`rel_same`), so a
     loop's frame holds after every run of its body (`rel_frame`).
  5. Relative completeness.
  6. `programProvable_iff_holds`.
-/

import LHL.Vcgen.Vcgen
import LHL.Logic.Contracts

namespace LHL.Vcgen

open LHL

/-! ## 1. The reference generator -/

/-- A postcondition for the first part of a sequence (or a loop body):
    falling off the end continues with `k`, a return goes to `Q`. -/
def onExit (k : State → Prop) (Q : Exit → Prop) : Exit → Prop
  | .ok σ => k σ
  | .ret mv σ => Q (.ret mv σ)

/-- The verification condition of `c` from `σ` against `Q`, without
    joins (both branches of a conditional get the continuation), cuts
    or labels.  Loops carry their invariant and frame as in `vcj`. -/
def vc (F : ProcTable) (Γ : Contracts) (U V : List Slot) (σ₀ : State) :
    ACmd → (Exit → Prop) → State → Prop
  | .skip, Q, σ => Q (.ok σ)
  | .lassign x e, Q, σ => OkThen (evalExpr e σ) fun v => Q (.ok (σ.updLocal x v))
  | .gassign gx e, Q, σ => OkThen (evalExpr e σ) fun v => Q (.ok (σ.updGVar gx v))
  | .store ga idx val, Q, σ =>
      OkThen (evalExpr idx σ) fun i => OkThen (evalExpr val σ) fun v =>
        (0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length) ∧
        Q (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)))
  | .havocL x, Q, σ => ∀ v, Q (.ok (σ.updLocal x v))
  | .havocG gx, Q, σ => ∀ v, Q (.ok (σ.updGVar gx v))
  | .assert b, Q, σ => OkThen (evalBExpr b σ) fun bv => bv = true ∧ Q (.ok σ)
  | .assume b, Q, σ => OkThen (evalBExpr b σ) fun bv => bv = true → Q (.ok σ)
  | .ret, Q, σ => Q (.ret none σ)
  | .retv e, Q, σ => OkThen (evalExpr e σ) fun v => Q (.ret (some v) σ)
  | .call p args, Q, σ =>
      OkThen (evalArgs args σ) fun vs =>
        callVC F Γ p (σ.glob, vs) 0 fun e => Q (.ok { glob := e.state.glob, loc := σ.loc })
  | .lcall x p args, Q, σ =>
      OkThen (evalArgs args σ) fun vs =>
        callVC F Γ p (σ.glob, vs) 0 fun e =>
          retThen e fun v => Q (.ok { glob := e.state.glob, loc := upd σ.loc x v })
  | .seq c₁ c₂, Q, σ =>
      vc F Γ U V σ₀ c₁ (onExit (fun σ' => vc F Γ U V σ₀ c₂ Q σ') Q) σ
  | .ite b c₁ c₂ _, Q, σ =>
      OkThen (evalBExpr b σ) fun bv =>
        (bv = true → vc F Γ U V σ₀ c₁ Q σ) ∧ (bv = false → vc F Γ U V σ₀ c₂ Q σ)
  | .whileDo inv b c, Q, σ =>
      inv σ₀ σ ∧
      ∀ σ', inv σ₀ σ' → Frame (frameAfter U c V) σ σ' →
        OkThen (evalBExpr b σ') fun bv =>
          (bv = true → vc F Γ U V σ₀ c
            (onExit (fun σ'' => inv σ₀ σ'' ∧ Frame (frameAfter U c V) σ σ'') Q) σ') ∧
          (bv = false → Q (.ok σ'))

/-! ## 2. `vcj` against `vc` -/

theorem okThen_mono {α : Type} {r : Except Fault α} {k k' : α → Prop}
    (hk : ∀ v, k v → k' v) (h : OkThen r k) : OkThen r k' := by
  cases r with
  | error _ => exact h
  | ok v => exact hk v h

theorem okThen_elim2 {α : Type} {r : Except Fault α} {k₁ k₂ : α → Prop} {P : Prop}
    (h₁ : OkThen r k₁) (h₂ : OkThen r k₂) (h : ∀ v, k₁ v → k₂ v → P) : P := by
  cases r with
  | error _ => exact h₁.elim
  | ok v => exact h v h₁ h₂

theorem onExit_mono {k k' : State → Prop} {Q Q' : Exit → Prop}
    (hk : ∀ σ, k σ → k' σ) (hQ : ∀ e, Q e → Q' e) :
    ∀ e, onExit k Q e → onExit k' Q' e
  | .ok σ, h => hk σ h
  | .ret _ _, h => hQ _ h

theorem callVC_mono {F : ProcTable} {Γ : Contracts} {p : PName} {i : InitialState} {n n' : Nat}
    {k k' : Exit → Prop} (hk : ∀ e, k e → k' e) (h : callVC F Γ p i n k) :
    callVC F Γ p i n' k' :=
  ⟨h.1, h.2.1, fun e he => hk e (h.2.2 e he)⟩

section
variable {F : ProcTable} {Γ : Contracts} {U V : List Slot} {σ₀ : State}

/-- The conditions are monotone in the postcondition. -/
theorem vc_mono : ∀ (ac : ACmd) {Q Q' : Exit → Prop} {σ : State},
    (∀ e, Q e → Q' e) → vc F Γ U V σ₀ ac Q σ → vc F Γ U V σ₀ ac Q' σ
  | .skip, _, _, _, hQ, h => hQ _ h
  | .lassign _ _, _, _, _, hQ, h => okThen_mono (fun _ => hQ _) h
  | .gassign _ _, _, _, _, hQ, h => okThen_mono (fun _ => hQ _) h
  | .store _ _ _, _, _, _, hQ, h =>
      okThen_mono (fun _ h' => okThen_mono (fun _ h'' => ⟨h''.1, hQ _ h''.2⟩) h') h
  | .havocL _, _, _, _, hQ, h => fun v => hQ _ (h v)
  | .havocG _, _, _, _, hQ, h => fun v => hQ _ (h v)
  | .assert _, _, _, _, hQ, h => okThen_mono (fun _ h' => ⟨h'.1, hQ _ h'.2⟩) h
  | .assume _, _, _, _, hQ, h => okThen_mono (fun _ h' hb => hQ _ (h' hb)) h
  | .ret, _, _, _, hQ, h => hQ _ h
  | .retv _, _, _, _, hQ, h => okThen_mono (fun _ => hQ _) h
  | .call _ _, _, _, _, hQ, h => okThen_mono (fun _ => callVC_mono (fun _ => hQ _)) h
  | .lcall _ _ _, _, _, _, hQ, h =>
      okThen_mono (fun _ => callVC_mono (fun e h' => by
        unfold retThen at h' ⊢
        split at h'
        · exact hQ _ h'
        · exact h'.elim)) h
  | .seq c₁ c₂, _, _, _, hQ, h =>
      vc_mono c₁ (onExit_mono (fun _ => vc_mono c₂ hQ) hQ) h
  | .ite _ c₁ c₂ _, _, _, _, hQ, h =>
      okThen_mono (fun _ h' => ⟨fun hb => vc_mono c₁ hQ (h'.1 hb),
        fun hb => vc_mono c₂ hQ (h'.2 hb)⟩) h
  | .whileDo _ _ c, _, _, _, hQ, h =>
      ⟨h.1, fun σ' hi hf => okThen_mono (fun _ h' =>
        ⟨fun hb => vc_mono c (onExit_mono (fun _ x => x) hQ) (h'.1 hb),
         fun hb => hQ _ (h'.2 hb)⟩) (h.2 σ' hi hf)⟩

theorem vc_congr {ac : ACmd} {Q Q' : Exit → Prop} {σ : State}
    (h : ∀ e, Q e ↔ Q' e) : vc F Γ U V σ₀ ac Q σ ↔ vc F Γ U V σ₀ ac Q' σ :=
  ⟨vc_mono ac fun e => (h e).1, vc_mono ac fun e => (h e).2⟩

theorem onExit_onExit (k K : State → Prop) (R : Exit → Prop) :
    ∀ e, onExit k (onExit K R) e ↔ onExit k R e
  | .ok _ => Iff.rfl
  | .ret _ _ => Iff.rfl

/-- A postcondition is its own split into "falling off the end" and
    "returning". -/
theorem onExit_self (Q : Exit → Prop) : ∀ e, onExit (fun σ => Q (.ok σ)) Q e ↔ Q e
  | .ok _ => Iff.rfl
  | .ret _ _ => Iff.rfl

theorem callVC_decomp {p : PName} {i : InitialState} {n : Nat} {K : State → Prop}
    (g : Exit → State) :
    callVC F Γ p i 0 (fun e => K (g e)) ↔
      callVC F Γ p i 0 (fun _ => True) ∧ ∀ σ', callPost Γ p i n (fun e => σ' = g e) → K σ' := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2, fun _ _ => trivial⟩, fun σ' ⟨e, he, hσ⟩ => hσ ▸ h3 e he⟩
  · rintro ⟨⟨h1, h2, -⟩, h⟩
    exact ⟨h1, h2, fun e he => h _ ⟨e, he, rfl⟩⟩

theorem retThen_iff {e : Exit} {k : Int → Prop} : retThen e k ↔ ∃ v, e.retVal = some v ∧ k v := by
  unfold retThen
  split <;> simp_all

theorem lcallVC_decomp {p : PName} {i : InitialState} {n : Nat} {K : State → Prop}
    (g : Exit → Int → State) :
    callVC F Γ p i 0 (fun e => retThen e fun v => K (g e v)) ↔
      callVC F Γ p i 0 (fun e => retThen e fun _ => True) ∧
      ∀ σ', callPost Γ p i n (fun e => ∃ v, e.retVal = some v ∧ σ' = g e v) → K σ' := by
  simp only [retThen_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, fun e he => ?_⟩, fun σ' ⟨e, he, v, hv, hσ⟩ => ?_⟩
    · obtain ⟨v, hv, -⟩ := h3 e he
      exact ⟨v, hv, trivial⟩
    · obtain ⟨v', hv', hk⟩ := h3 e he
      rw [hv] at hv'
      cases hv'
      exact hσ ▸ hk
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    refine ⟨h1, h2, fun e he => ?_⟩
    obtain ⟨v, hv, -⟩ := h3 e he
    exact ⟨v, hv, h _ ⟨e, he, v, hv, rfl⟩⟩

/-- **Decomposition.**  The conditions of `c` against `onExit K R` are
    its conditions against `onExit True R` and `K` on every state `rel`
    admits (at any position `k`). -/
theorem vc_decomp : ∀ (k : Ix) (ac : ACmd) (K : State → Prop) (R : Exit → Prop) (σ : State),
    vc F Γ U V σ₀ ac (onExit K R) σ ↔
      vc F Γ U V σ₀ ac (onExit (fun _ => True) R) σ ∧ ∀ σ', rel F Γ U V σ₀ k ac σ σ' → K σ'
  | _, .skip, K, R, σ => by simp [vc, rel, onExit]
  | _, .lassign x e, K, R, σ => by
      simp only [vc, rel]; cases evalExpr e σ <;> simp [OkThen, onExit]
  | _, .gassign x e, K, R, σ => by
      simp only [vc, rel]; cases evalExpr e σ <;> simp [OkThen, onExit]
  | _, .store ga idx val, K, R, σ => by
      simp only [vc, rel]
      cases evalExpr idx σ <;> simp only [OkThen, false_and] <;>
        cases evalExpr val σ <;> simp [onExit]
  | _, .havocL x, K, R, σ => by simp [vc, rel, onExit]
  | _, .havocG x, K, R, σ => by simp [vc, rel, onExit]
  | _, .assert b, K, R, σ => by
      simp only [vc, rel]; cases evalBExpr b σ <;> simp [OkThen, onExit]
  | _, .assume b, K, R, σ => by
      simp only [vc, rel]; cases evalBExpr b σ <;> simp [OkThen, onExit, Hyp]
  | _, .ret, K, R, σ => by simp [vc, rel, onExit]
  | _, .retv e, K, R, σ => by
      simp only [vc, rel]; cases evalExpr e σ <;> simp [OkThen, onExit]
  | _, .call p args, K, R, σ => by
      simp only [vc, rel]
      cases evalArgs args σ with
      | error _ => simp [OkThen]
      | ok vs => exact callVC_decomp (K := K) (fun e => { glob := e.state.glob, loc := σ.loc })
  | _, .lcall x p args, K, R, σ => by
      simp only [vc, rel]
      cases evalArgs args σ with
      | error _ => simp [OkThen]
      | ok vs =>
          exact lcallVC_decomp (K := K) (fun e v => { glob := e.state.glob, loc := upd σ.loc x v })
  | k, .seq c₁ c₂, K, R, σ => by
      simp only [vc, rel]
      rw [vc_congr (onExit_onExit _ K R), vc_congr (onExit_onExit _ (fun _ => True) R)]
      rw [vc_decomp k c₁ _ R σ,
        vc_decomp k c₁ (fun σ' => vc F Γ U V σ₀ c₂ (onExit (fun _ => True) R) σ') R σ]
      constructor
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨h₁, fun σm hm =>
          ((vc_decomp (k.add c₁.ix) c₂ K R σm).1 (h₂ σm hm)).1⟩, ?_⟩
        rintro σ' ⟨σm, hm, hm'⟩
        exact ((vc_decomp (k.add c₁.ix) c₂ K R σm).1 (h₂ σm hm)).2 σ' hm'
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨h₁, fun σm hm => (vc_decomp (k.add c₁.ix) c₂ K R σm).2
          ⟨h₂ σm hm, fun σ' hm' => h₃ σ' ⟨σm, hm, hm'⟩⟩⟩
  | k, .ite b c₁ c₂ _, K, R, σ => by
      simp only [vc, rel]
      cases evalBExpr b σ with
      | error _ => simp [OkThen]
      | ok bv =>
          cases bv
          · simp [OkThen, Join, vc_decomp (Ix.add { k with cond := k.cond + 1 } c₁.ix) c₂ K R σ]
          · simp [OkThen, Join, vc_decomp { k with cond := k.cond + 1 } c₁ K R σ]
  | k, .whileDo inv b c, K, R, σ => by
      simp only [vc, rel]
      rw [show (vc F Γ U V σ₀ c
            (onExit (fun σ'' => inv σ₀ σ'' ∧ Frame (frameAfter U c V) σ σ'') (onExit K R))) =
          (vc F Γ U V σ₀ c
            (onExit (fun σ'' => inv σ₀ σ'' ∧ Frame (frameAfter U c V) σ σ'') R)) from
        funext fun σ' => propext (vc_congr (onExit_onExit _ K R)),
        show (vc F Γ U V σ₀ c
            (onExit (fun σ'' => inv σ₀ σ'' ∧ Frame (frameAfter U c V) σ σ'')
              (onExit (fun _ => True) R))) =
          (vc F Γ U V σ₀ c
            (onExit (fun σ'' => inv σ₀ σ'' ∧ Frame (frameAfter U c V) σ σ'') R)) from
        funext fun σ' => propext (vc_congr (onExit_onExit _ _ R))]
      constructor
      · rintro ⟨h₀, h⟩
        refine ⟨⟨h₀, fun σ' hi hf => ?_⟩, fun σ' ⟨hi, hf, hb⟩ => ?_⟩
        · exact okThen_mono (fun bv h' => ⟨h'.1, fun _ => trivial⟩) (h σ' hi hf)
        · exact okThen_elim2 (h σ' hi hf) hb fun bv h' hb' => h'.2 hb'
      · rintro ⟨⟨h₀, h⟩, hK⟩
        refine ⟨h₀, fun σ' hi hf => ?_⟩
        have h1 := h σ' hi hf
        have h2 := fun hb => hK σ' ⟨hi, hf, hb⟩
        revert h1 h2
        cases evalBExpr b σ' with
        | error _ => simp [OkThen]
        | ok bv => cases bv <;> simp [OkThen, onExit, Hyp]

/-- **`vcj` is sound** with respect to the reference conditions. -/
theorem vcj_sound : ∀ (k : Ix) (ac : ACmd) (K : State → Prop) (R : Exit → Prop)
    (σ : State), vcj F Γ U V σ₀ R k ac K σ → vc F Γ U V σ₀ ac (onExit K R) σ
  | _, .skip, _, _, _, h => h
  | _, .lassign .., _, _, _, h => h
  | _, .gassign .., _, _, _, h => h
  | _, .store .., _, _, _, h => h
  | _, .havocL _, _, _, _, h => h
  | _, .havocG _, _, _, _, h => h
  | _, .assert _, _, _, _, h => h
  | _, .assume _, _, _, _, h => h
  | _, .ret, _, _, _, h => h
  | _, .retv _, _, _, _, h => h
  | _, .call .., _, _, _, h => h
  | _, .lcall .., _, _, _, h => h
  | k, .seq c₁ c₂, K, R, σ, h => by
      simp only [vcj] at h
      simp only [vc]
      refine (vc_congr (onExit_onExit _ K R)).2 ?_
      exact vc_mono c₁ (onExit_mono (fun σ' h' => vcj_sound _ c₂ K R σ' h') (fun _ x => x))
        (vcj_sound k c₁ _ R σ h)
  | k, .ite b c₁ c₂ none, K, R, σ, h => by
      simp only [vcj, At, Rest, Hyp] at h
      obtain ⟨hb, hK⟩ := h
      simp only [vc]
      revert hb hK
      simp only [rel]
      cases evalBExpr b σ with
      | error _ => simp [OkThen]
      | ok bv =>
          cases bv
          · intro hb hK
            show (_ → _) ∧ (_ → _)
            exact ⟨fun h => (nomatch h), fun _ =>
              (vc_decomp (Ix.add { k with cond := k.cond + 1 } c₁.ix) c₂ K R σ).2
              ⟨vcj_sound _ c₂ _ R σ (hb.2 rfl),
                fun σ' h' => hK σ' (show (_ ∧ _) ∨ (_ ∧ _) from .inr ⟨rfl, h'⟩)⟩⟩
          · intro hb hK
            show (_ → _) ∧ (_ → _)
            exact ⟨fun _ => (vc_decomp { k with cond := k.cond + 1 } c₁ K R σ).2
              ⟨vcj_sound _ c₁ _ R σ (hb.1 rfl),
                fun σ' h' => hK σ' (show (_ ∧ _) ∨ (_ ∧ _) from .inl ⟨rfl, h'⟩)⟩,
              fun h => nomatch h⟩
  | k, .ite b c₁ c₂ (some φ), K, R, σ, h => by
      simp only [vcj, At, Rest, Hyp, Lbl] at h
      obtain ⟨hb, hK⟩ := h
      simp only [vc]
      exact okThen_mono (fun bv h' =>
        ⟨fun hbv => vc_mono c₁ (onExit_mono (fun σ' hφ => hK σ' hφ.1 hφ.2) (fun _ x => x))
            (vcj_sound _ c₁ _ R σ (h'.1 hbv)),
         fun hbv => vc_mono c₂ (onExit_mono (fun σ' hφ => hK σ' hφ.1 hφ.2) (fun _ x => x))
            (vcj_sound _ c₂ _ R σ (h'.2 hbv))⟩) hb
  | k, .whileDo inv b c, K, R, σ, h => by
      simp only [vcj, At, Rest, Hyp, Lbl] at h
      simp only [vc]
      refine ⟨h.1, fun σ' hi hf =>
        okThen_mono (fun bv h' => ⟨fun hbv => ?_, h'.2⟩) (h.2 σ' hi hf)⟩
      exact (vc_congr (onExit_onExit _ K R)).2 (vcj_sound _ c _ R σ' (h'.1 hbv))

/-- **`vcj` is complete** for cut-free commands. -/
theorem vcj_complete : ∀ (k : Ix) (ac : ACmd), ac.CutFree →
    ∀ (K : State → Prop) (R : Exit → Prop) (σ : State),
      vc F Γ U V σ₀ ac (onExit K R) σ → vcj F Γ U V σ₀ R k ac K σ
  | _, .skip, _, _, _, _, h => h
  | _, .lassign .., _, _, _, _, h => h
  | _, .gassign .., _, _, _, _, h => h
  | _, .store .., _, _, _, _, h => h
  | _, .havocL _, _, _, _, _, h => h
  | _, .havocG _, _, _, _, _, h => h
  | _, .assert _, _, _, _, _, h => h
  | _, .assume _, _, _, _, _, h => h
  | _, .ret, _, _, _, _, h => h
  | _, .retv _, _, _, _, _, h => h
  | _, .call .., _, _, _, _, h => h
  | _, .lcall .., _, _, _, _, h => h
  | k, .seq c₁ c₂, hcf, K, R, σ, h => by
      simp only [vc] at h
      simp only [vcj]
      have h := (vc_congr (onExit_onExit _ K R)).1 h
      exact vcj_complete k c₁ hcf.1 _ R σ
        (vc_mono c₁ (onExit_mono (fun σ' h' => vcj_complete _ c₂ hcf.2 K R σ' h')
          (fun _ x => x)) h)
  | k, .ite b c₁ c₂ none, hcf, K, R, σ, h => by
      simp only [vc] at h
      simp only [vcj, rel, At, Rest, Hyp, Join]
      revert h
      cases evalBExpr b σ with
      | error _ => simp [OkThen]
      | ok bv =>
          cases bv
          · intro h
            have := (vc_decomp (Ix.add { k with cond := k.cond + 1 } c₁.ix) c₂ K R σ).1 (h.2 rfl)
            refine ⟨show (_ → _) ∧ (_ → _) from
              ⟨fun h => (nomatch h), fun _ => vcj_complete _ c₂ hcf.2.2 _ R σ this.1⟩, ?_⟩
            intro σ' hr
            rcases (hr : (_ ∧ _) ∨ (_ ∧ _)) with ⟨h, -⟩ | ⟨-, h'⟩
            · cases h
            · exact this.2 σ' h'
          · intro h
            have := (vc_decomp { k with cond := k.cond + 1 } c₁ K R σ).1 (h.1 rfl)
            refine ⟨show (_ → _) ∧ (_ → _) from
              ⟨fun _ => vcj_complete _ c₁ hcf.2.1 _ R σ this.1, fun h => nomatch h⟩, ?_⟩
            intro σ' hr
            rcases (hr : (_ ∧ _) ∨ (_ ∧ _)) with ⟨-, h'⟩ | ⟨h, -⟩
            · exact this.2 σ' h'
            · cases h
  | _, .ite _ _ _ (some _), hcf, _, _, _, _ => nomatch hcf.1
  | k, .whileDo inv b c, hcf, K, R, σ, h => by
      simp only [vc] at h
      simp only [vcj, At, Rest, Hyp, Lbl]
      refine ⟨h.1, fun σ' hi hf =>
        okThen_mono (fun bv h' => ⟨fun hbv => ?_, h'.2⟩) (h.2 σ' hi hf)⟩
      exact vcj_complete _ c hcf _ R σ' ((vc_congr (onExit_onExit _ K R)).1 (h'.1 hbv))

theorem vcj_iff {k : Ix} {ac : ACmd} (hcf : ac.CutFree) {K : State → Prop}
    {R : Exit → Prop} {σ : State} :
    vcj F Γ U V σ₀ R k ac K σ ↔ vc F Γ U V σ₀ ac (onExit K R) σ :=
  ⟨vcj_sound k ac K R σ, vcj_complete k ac hcf K R σ⟩

end

/-! ### Frames as equations -/

theorem Frame_iff : ∀ (S : List Slot) (σ₀ σ : State), Frame S σ₀ σ ↔ ∀ s ∈ S, s.Same σ₀ σ
  | [], _, _ => by simp [Frame]
  | s :: S, σ₀, σ => by simp [Frame, Frame_iff S]

theorem Slot.same_refl (s : Slot) (σ : State) : s.Same σ σ := by
  cases s <;> rfl

theorem Slot.same_symm {s : Slot} {σ₁ σ₂ : State} (h : s.Same σ₁ σ₂) : s.Same σ₂ σ₁ := by
  cases s <;> simp only [Slot.Same] at * <;> rw [h]

theorem Slot.same_trans {s : Slot} {σ₁ σ₂ σ₃ : State} (h₁ : s.Same σ₁ σ₂) (h₂ : s.Same σ₂ σ₃) :
    s.Same σ₁ σ₃ := by
  cases s <;> simp only [Slot.Same] at * <;> rw [h₂, h₁]

theorem Frame.refl (S : List Slot) (σ : State) : Frame S σ σ :=
  (Frame_iff S σ σ).2 fun s _ => s.same_refl σ

theorem Frame.symm {S : List Slot} {σ₁ σ₂ : State} (h : Frame S σ₁ σ₂) : Frame S σ₂ σ₁ :=
  (Frame_iff S _ _).2 fun s hs => Slot.same_symm ((Frame_iff S _ _).1 h s hs)

theorem Frame.trans {S : List Slot} {σ₁ σ₂ σ₃ : State} (h₁ : Frame S σ₁ σ₂)
    (h₂ : Frame S σ₂ σ₃) : Frame S σ₁ σ₃ :=
  (Frame_iff S _ _).2 fun s hs =>
    Slot.same_trans ((Frame_iff S _ _).1 h₁ s hs) ((Frame_iff S _ _).1 h₂ s hs)

/-! ## 3. Soundness -/

/-- A discharged contract table: every admitted call is met either by
    the conditions of an annotation of the body (recursion allowed), or
    semantically, by `Safe` (an exact contract, or a `ProcHolds` proved
    by another method).  The vcgen method itself uses `Valid`, below. -/
def Discharged (F : ProcTable) (Γ : Contracts) : Prop :=
  ∀ (p : PName) (proc : Proc) (i : InitialState),
    F p = some proc → (Γ p).pre i →
      (∃ (ac : ACmd) (U V : List Slot), ac.erase = proc.body ∧
        vc F Γ U V (calleeEntry i.1 proc i.2) ac ((Γ p).post i) (calleeEntry i.1 proc i.2)) ∨
      Safe F proc.body (calleeEntry i.1 proc i.2) ((Γ p).post i)

/-- A valid contract table for the generator: every call the
    precondition of a defined procedure admits is met by the conditions
    of some annotation of its body. -/
def Valid (F : ProcTable) (Γ : Contracts) : Prop :=
  ∀ (p : PName) (proc : Proc) (i : InitialState),
    F p = some proc → (Γ p).pre i →
      ∃ (ac : ACmd) (U V : List Slot), ac.erase = proc.body ∧
        vc F Γ U V (calleeEntry i.1 proc i.2) ac ((Γ p).post i) (calleeEntry i.1 proc i.2)

theorem Valid.discharged {F : ProcTable} {Γ : Contracts} (h : Valid F Γ) : Discharged F Γ :=
  fun p proc i hp hpre => .inl (h p proc i hp hpre)

/-- A call's conditions, a discharged table and the callee's
    derivation: the derivation ends in an exit the contract's
    postcondition admits, and the rest of the caller's conditions hold
    of it. -/
theorem callVC_sound {F : ProcTable} {Γ : Contracts} (hΓ : Discharged F Γ)
    {p : PName} {i : InitialState} {proc : Proc} {o : Except Fault Exit} {n : Nat}
    {k : Exit → Prop} (hF : F p = some proc)
    (hbody : BigStep F proc.body (calleeEntry i.1 proc i.2) o)
    (ih : ∀ (ac : ACmd) (U V : List Slot) (σ₀ : State) (Q : Exit → Prop), ac.erase = proc.body →
      vc F Γ U V σ₀ ac Q (calleeEntry i.1 proc i.2) → ∃ e, o = .ok e ∧ Q e)
    (h : callVC F Γ p i n k) : ∃ e, o = .ok e ∧ k e := by
  obtain ⟨-, hpre, hpost⟩ := h
  have : ∃ e, o = .ok e ∧ (Γ p).post i e := by
    rcases hΓ p proc i hF hpre with ⟨ac, U, V, hE, hvc⟩ | hs
    · exact ih ac U V _ _ hE hvc
    · exact hs o hbody
  obtain ⟨e, rfl, he⟩ := this
  exact ⟨e, rfl, hpost e he⟩

/-- A call's conditions exclude an undefined callee. -/
theorem callVC_defined {F : ProcTable} {Γ : Contracts} {p : PName} {i : InitialState} {n : Nat}
    {k : Exit → Prop} (hF : F p = none) (h : callVC F Γ p i n k) : False := by
  have := h.1
  simp only [Lbl, hF] at this
  cases this

theorem vc_sound_aux {F : ProcTable} {Γ : Contracts} (hΓ : Discharged F Γ)
    {c : Cmd} {σ : State} {o : Except Fault Exit} (h : BigStep F c σ o) :
    ∀ (ac : ACmd) (U V : List Slot) (σ₀ : State) (Q : Exit → Prop), ac.erase = c →
      vc F Γ U V σ₀ ac Q σ → ∃ e, o = .ok e ∧ Q e := by
  induction h with
  | skip =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      exact ⟨_, rfl, hvc⟩
  | lassign_ok he =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, he] at hvc; exact ⟨_, rfl, hvc⟩
  | lassign_err he =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, he] at hvc; exact hvc.elim
  | gassign_ok he =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, he] at hvc; exact ⟨_, rfl, hvc⟩
  | gassign_err he =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, he] at hvc; exact hvc.elim
  | store_ok hi hv =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hi, hv] at hvc; exact ⟨_, rfl, hvc.2⟩
  | store_oob hi hv hn =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hi, hv] at hvc; exact (hn hvc.1).elim
  | store_err_idx hi =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hi] at hvc; exact hvc.elim
  | store_err_val hi hv =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hi, hv] at hvc; exact hvc.elim
  | havocL v =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      exact ⟨_, rfl, hvc v⟩
  | havocG v =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      exact ⟨_, rfl, hvc v⟩
  | assert_ok hb =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hb] at hvc; exact ⟨_, rfl, hvc.2⟩
  | assert_false hb =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hb] at hvc; exact absurd hvc.1 Bool.false_ne_true
  | assert_err hb =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hb] at hvc; exact hvc.elim
  | assume_ok hb =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hb] at hvc; exact ⟨_, rfl, hvc rfl⟩
  | assume_err hb =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hb] at hvc; exact hvc.elim
  | ret =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      exact ⟨_, rfl, hvc⟩
  | retv_ok he =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, he] at hvc; exact ⟨_, rfl, hvc⟩
  | retv_err he =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, he] at hvc; exact hvc.elim
  | call_err_args ha =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, ha] at hvc; exact hvc.elim
  | call_undef ha hF =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, ha] at hvc; exact (callVC_defined hF hvc).elim
  | call_err_body ha hF hb ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, ha] at hvc
      obtain ⟨_, h, _⟩ := callVC_sound hΓ hF hb ih hvc
      cases h
  | call_ok ha hF hb ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, ha] at hvc
      obtain ⟨_, h, he⟩ := callVC_sound hΓ hF hb ih hvc
      cases h
      exact ⟨_, rfl, he⟩
  | lcall_err_args ha =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, ha] at hvc; exact hvc.elim
  | lcall_undef ha hF =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, ha] at hvc; exact (callVC_defined hF hvc).elim
  | lcall_err_body ha hF hb ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, ha] at hvc
      obtain ⟨_, h, _⟩ := callVC_sound hΓ hF hb ih hvc
      cases h
  | lcall_ok ha hF hb ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, ha] at hvc
      obtain ⟨_, h, he⟩ := callVC_sound hΓ hF hb ih hvc
      cases h
      exact ⟨_, rfl, he⟩
  | lcall_noval ha hF hb hnone ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, ha] at hvc
      obtain ⟨_, h, he⟩ := callVC_sound hΓ hF hb ih hvc
      cases h
      simp only [retThen, hnone] at he
  | seq_err _ ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      obtain ⟨_, h, _⟩ := ih _ _ _ _ _ rfl hvc
      cases h
  | seq_ret _ ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      obtain ⟨_, h, he⟩ := ih _ _ _ _ _ rfl hvc
      cases h
      exact ⟨_, rfl, he⟩
  | seq_ok _ _ ih₁ ih₂ =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      obtain ⟨_, h, he⟩ := ih₁ _ _ _ _ _ rfl hvc
      cases h
      exact ih₂ _ _ _ _ _ rfl he
  | ite_err hb =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hb] at hvc; exact hvc.elim
  | ite_true hb _ ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hb] at hvc
      exact ih _ _ _ _ _ rfl (hvc.1 rfl)
  | ite_false hb _ ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      simp only [vc, hb] at hvc
      exact ih _ _ _ _ _ rfl (hvc.2 rfl)
  | while_err hb =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      have h := hvc.2 _ hvc.1 (Frame.refl _ _)
      simp only [hb] at h; exact h.elim
  | while_false hb =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      have h := hvc.2 _ hvc.1 (Frame.refl _ _)
      simp only [hb] at h; exact ⟨_, rfl, h.2 rfl⟩
  | while_true_ok hb _ _ ih₁ ih₂ =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      have h := hvc.2 _ hvc.1 (Frame.refl _ _)
      simp only [hb] at h
      obtain ⟨_, he, hi⟩ := ih₁ _ _ _ _ _ rfl (h.1 rfl)
      cases he
      -- the loop again, from the state after the iteration: its frame
      -- (relative to that state) and the first one agree on their slots
      refine ih₂ (.whileDo _ _ _) U V σ₀ Q rfl ⟨hi.1, fun σ' hinv hfr => ?_⟩
      exact okThen_mono (fun _ h' => ⟨fun hbv => vc_mono _ (onExit_mono
          (fun _ h'' => ⟨h''.1, Frame.trans (Frame.symm hi.2) h''.2⟩) (fun _ x => x)) (h'.1 hbv),
        h'.2⟩) (hvc.2 σ' hinv (Frame.trans hi.2 hfr))
  | while_true_ret hb _ ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      have h := hvc.2 _ hvc.1 (Frame.refl _ _)
      simp only [hb] at h
      obtain ⟨_, he, hi⟩ := ih _ _ _ _ _ rfl (h.1 rfl)
      cases he
      exact ⟨_, rfl, hi⟩
  | while_true_err hb _ ih =>
      intro ac U V σ₀ Q hE hvc; cases ac <;> cases hE
      have h := hvc.2 _ hvc.1 (Frame.refl _ _)
      simp only [hb] at h
      obtain ⟨_, he, _⟩ := ih _ _ _ _ _ rfl (h.1 rfl)
      cases he

/-- **Soundness**, under a discharged contract table. -/
theorem vc_sound_discharged {F : ProcTable} {Γ : Contracts} (hΓ : Discharged F Γ)
    {ac : ACmd} {c : Cmd} (hE : ac.erase = c) {U V : List Slot} {σ₀ σ : State}
    {Q : Exit → Prop} (h : vc F Γ U V σ₀ ac Q σ) : Safe F c σ Q :=
  fun _ ho => vc_sound_aux hΓ ho ac U V σ₀ Q hE h

/-- **Soundness.**  Under a valid contract table, the conditions of an
    annotated command give `Safe` for the command it erases to. -/
theorem vc_sound {F : ProcTable} {Γ : Contracts} (hΓ : Valid F Γ)
    {ac : ACmd} {c : Cmd} (hE : ac.erase = c) {U V : List Slot} {σ₀ σ : State}
    {Q : Exit → Prop} (h : vc F Γ U V σ₀ ac Q σ) : Safe F c σ Q :=
  vc_sound_discharged hΓ.discharged hE h

/-- A discharged entry holds of its procedure, on the semantics. -/
theorem contract_sound_discharged {F : ProcTable} {Γ : Contracts} (hΓ : Discharged F Γ)
    {p : PName} {proc : Proc} {i : InitialState} (hF : F p = some proc)
    (hpre : (Γ p).pre i) :
    Safe F proc.body (calleeEntry i.1 proc i.2) ((Γ p).post i) := by
  rcases hΓ p proc i hF hpre with ⟨ac, U, V, hE, hvc⟩ | hs
  · exact vc_sound_discharged hΓ hE hvc
  · exact hs

/-- An entry of a valid table holds of its procedure, on the semantics. -/
theorem contract_sound {F : ProcTable} {Γ : Contracts} (hΓ : Valid F Γ)
    {p : PName} {proc : Proc} {i : InitialState} (hF : F p = some proc)
    (hpre : (Γ p).pre i) :
    Safe F proc.body (calleeEntry i.1 proc i.2) ((Γ p).post i) :=
  contract_sound_discharged hΓ.discharged hF hpre

/-- The exact contracts are discharged, semantically (`exact_holds`). -/
theorem exact_discharged (F : ProcTable) : Discharged F (ExactContracts F) :=
  fun _ _ _ hp hpre => .inr (exact_holds hp hpre)

/-! ### Whole programs -/

theorem annContracts_some {F : ProcTable} {A : Annots} {p : PName} {a : ProcAnn}
    (h : findAnn A p = some a) : annContracts F A p = a.contract F p := by
  simp [annContracts, h]

theorem annContracts_none {F : ProcTable} {A : Annots} {p : PName}
    (h : findAnn A p = none) : annContracts F A p = Contract.unusable := by
  simp [annContracts, h]

/-- The conditions of every listed body make the contract table valid;
    an unlisted procedure admits no call. -/
theorem procsVC_valid {prog : Program} {A : Annots} (h : ProcsVC prog A) :
    Valid prog.table (annContracts prog.table A) := by
  intro p proc i hF hpre
  cases ha : findAnn A p with
  | none =>
      rw [annContracts_none ha] at hpre
      exact hpre.elim
  | some a =>
      rw [annContracts_some ha] at hpre ⊢
      rw [ProcAnn.contract_post]
      obtain ⟨harity, hspec⟩ := ProcAnn.contract_pre.1 hpre
      have hj := h (p, a) (findAnn_mem ha) ha proc hF i hspec fun hb => harity hb proc hF
      exact ⟨_, _, _, annot_erase _ _ _,
        (vc_congr (onExit_self _)).1 (vcj_sound _ _ _ _ _ hj)⟩

/-- `ProcHolds` from the conditions of the listed bodies and an
    adaptation of `p`'s contract to `s`. -/
theorem procHolds_of_vc {prog : Program} {A : Annots} {p : PName} {s : Contract}
    (h : ProcsVC prog A) (ha : AdaptVC prog.table A p s) : ProcHolds s prog.table p := by
  obtain ⟨proc, hF, hadapt⟩ := ha
  refine ⟨proc, hF, fun i hlen hpre => ?_⟩
  have hsafe := contract_sound (procsVC_valid h) hF (hadapt i hlen hpre).1
  intro o ho
  obtain ⟨e, rfl, he⟩ := hsafe o ho
  exact ⟨e, rfl, (hadapt i hlen hpre).2 e he⟩

/-- On an entry state, `main` called with no argument starts in that
    state. -/
theorem calleeEntry_of_entry {prog : Program} {σ₀ : State} (h : IsEntryState prog σ₀)
    (proc : Proc) : calleeEntry σ₀.glob proc [] = σ₀ := by
  obtain ⟨gv, contents, rfl, -⟩ := h
  unfold calleeEntry
  cases proc.params <;> rfl

/-- **Soundness for programs**, through `main`'s contract. -/
theorem holds_of_vc {prog : Program} {A : Annots} {s : Spec}
    (h : ProgramVC prog A s) : Holds s prog := by
  obtain ⟨hprocs, hmain, hentry⟩ := h
  obtain ⟨proc, hF⟩ := Option.isSome_iff_exists.1 hmain
  refine ⟨proc, hF, fun σ₀ hσ₀ hpre => ?_⟩
  obtain ⟨hcpre, hcpost⟩ := hentry σ₀ hσ₀ hpre
  have hsafe := contract_sound (procsVC_valid hprocs) hF hcpre
  simp only [calleeEntry_of_entry hσ₀] at hsafe
  intro o ho
  obtain ⟨e, rfl, he⟩ := hsafe o ho
  exact ⟨e, rfl, hcpost e he⟩

/-- **Soundness for programs**, `main`'s body checked directly against
    the program's specification. -/
theorem holds_of_mainVC {prog : Program} {A : Annots} {s : Spec} {invs : List Inv}
    {cuts : List (Option Inv)} (hprocs : ProcsVC prog A)
    (hmain : MainVC prog A s invs cuts) : Holds s prog := by
  obtain ⟨proc, hF, hbody⟩ := hmain
  exact ⟨proc, hF, fun σ₀ hσ₀ hpre => vc_sound (procsVC_valid hprocs) (annot_erase _ _ _)
    ((vc_congr (onExit_self _)).1 (vcj_sound _ _ _ _ _ (hbody σ₀ hσ₀ hpre)))⟩

/-! ## 4. Frames on the join relation

The slots a command does not write keep their value along every step
`rel` admits (`rel_same`): a loop through its frame, a call keeps the
caller's locals.  So the frame of a loop holds after every run of its
body that the conditions describe (`rel_frame`), which relative
completeness needs (section 5). -/

/-- All the globals unchanged: every global slot unchanged. -/
theorem Slot.same_of_glob {s : Slot} (hs : s.isGlobal = true) {σ₀ σ : State}
    (h : Slot.glob.Same σ₀ σ) : s.Same σ₀ σ := by
  cases s <;> simp_all [Slot.Same, Slot.isGlobal]

theorem Slot.same_locals {s : Slot} {σ σ' : State} (hs : s.isGlobal = false)
    (h : σ'.loc = σ.loc) : s.Same σ σ' := by
  cases s <;> simp_all [Slot.Same, Slot.isGlobal]

theorem hasGlob_iff : ∀ S : List Slot, hasGlob S = true ↔ Slot.glob ∈ S
  | [] => by simp [hasGlob]
  | s :: S => by
      cases s <;> simp [hasGlob, Slot.isGlob, hasGlob_iff S]

/-- A slot of `frameAfter U c S` is one `c` does not write, from `S` or,
    when `S` has all the globals at once, from `U`. -/
theorem frameAfter_mem {U : List Slot} {c : ACmd} {S : List Slot} {s : Slot}
    (hs : s ∈ frameAfter U c S) :
    c.writes s = false ∧ (s ∈ S ∨ (Slot.glob ∈ S ∧ s ∈ U)) := by
  unfold frameAfter at hs
  rw [List.mem_filter] at hs
  obtain ⟨hm, hw⟩ := hs
  simp only [Bool.not_eq_true'] at hw
  refine ⟨hw, ?_⟩
  split at hm
  · rename_i hg
    simp only [Bool.and_eq_true, hasGlob_iff] at hg
    rcases List.mem_append.1 hm with h | h
    · exact .inl h
    · exact .inr ⟨hg.1, h⟩
  · exact .inl hm

theorem globalSlots_global (prog : Program) : ∀ s ∈ globalSlots prog, s.isGlobal = true := by
  intro s hs
  simp only [globalSlots, List.mem_append, List.mem_map] at hs
  rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

section
variable {F : ProcTable} {Γ : Contracts} {U V : List Slot} {σ₀ : State}
  (hU : ∀ s ∈ U, s.isGlobal = true)
include hU

/-- The frame of `c` covers every slot `c` does not write that comes
    from `V` (or from `U`, when `V` has all the globals at once). -/
theorem frame_cover {c : ACmd} {σ σ' : State} (h : Frame (frameAfter U c V) σ σ') {s : Slot}
    (hw : c.writes s = false) (hs : s ∈ V ∨ (Slot.glob ∈ V ∧ s ∈ U)) : s.Same σ σ' := by
  rw [Frame_iff] at h
  unfold frameAfter at h
  by_cases hg : (hasGlob V && c.writes .glob) = true
  · rw [ite_eq_left hg] at h
    refine h s (List.mem_filter.2 ⟨?_, by simp [hw]⟩)
    rcases hs with hs | ⟨-, hs⟩
    · exact List.mem_append_left _ hs
    · exact List.mem_append_right _ hs
  · rw [ite_eq_right hg] at h
    rcases hs with hs | ⟨hgV, hs⟩
    · exact h s (List.mem_filter.2 ⟨hs, by simp [hw]⟩)
    · have hwg : c.writes .glob = false := by
        simp only [Bool.and_eq_true, hasGlob_iff, not_and] at hg
        simpa using hg hgV
      exact Slot.same_of_glob (hU s hs) (h _ (List.mem_filter.2 ⟨hgV, by simp [hwg]⟩))

/-- **The slots a command does not write keep their value** along every
    step `rel` admits. -/
theorem rel_same : ∀ {k : Ix} {c : ACmd} {σ σ' : State}, rel F Γ U V σ₀ k c σ σ' →
    ∀ s, c.writes s = false → (s ∈ V ∨ (Slot.glob ∈ V ∧ s ∈ U)) → s.Same σ σ'
  | _, .skip, _, _, h, s, _, _ => by subst h; exact s.same_refl _
  | _, .lassign x e, σ, _, h, s, hw, _ => by
      simp only [rel] at h
      cases he : evalExpr e σ <;> rw [he] at h
      · exact h.elim
      · subst h; cases s <;> simp_all [ACmd.writes, Slot.Same, State.updLocal, upd]
  | _, .gassign gx e, σ, _, h, s, hw, _ => by
      simp only [rel] at h
      cases he : evalExpr e σ <;> rw [he] at h
      · exact h.elim
      · subst h; cases s <;> simp_all [ACmd.writes, Slot.Same, State.updGVar, upd, Slot.isGlob]
  | _, .store ga idx val, σ, _, h, s, hw, _ => by
      simp only [rel] at h
      cases hi : evalExpr idx σ <;> rw [hi] at h
      · exact h.elim
      · cases hv : evalExpr val σ <;> rw [hv] at h
        · exact h.elim
        · subst h; cases s <;> simp_all [ACmd.writes, Slot.Same, State.updArr, upd, Slot.isGlob]
  | _, .havocL x, _, _, h, s, hw, _ => by
      obtain ⟨v, rfl⟩ := h
      cases s <;> simp_all [ACmd.writes, Slot.Same, State.updLocal, upd]
  | _, .havocG gx, _, _, h, s, hw, _ => by
      obtain ⟨v, rfl⟩ := h
      cases s <;> simp_all [ACmd.writes, Slot.Same, State.updGVar, upd, Slot.isGlob]
  | _, .assert _, _, _, h, s, _, _ => by subst h; exact s.same_refl _
  | _, .assume b, σ, _, h, s, _, _ => by
      simp only [rel] at h
      cases hb : evalBExpr b σ <;> rw [hb] at h
      · exact h.elim
      · obtain ⟨-, rfl⟩ := h; exact s.same_refl _
  | _, .ret, _, _, h, _, _, _ => h.elim
  | _, .retv _, _, _, h, _, _, _ => h.elim
  | _, .call p args, σ, _, h, s, hw, _ => by
      simp only [rel] at h
      cases ha : evalArgs args σ <;> rw [ha] at h
      · exact h.elim
      · obtain ⟨e, -, rfl⟩ := h
        exact Slot.same_locals (by simpa [ACmd.writes] using hw) rfl
  | _, .lcall x p args, σ, _, h, s, hw, _ => by
      simp only [rel] at h
      cases ha : evalArgs args σ <;> rw [ha] at h
      · exact h.elim
      · obtain ⟨e, -, v, -, rfl⟩ := h
        cases s <;> simp_all [ACmd.writes, Slot.Same, upd, Slot.isGlobal]
  | _, .seq c₁ c₂, _, _, h, s, hw, hs => by
      obtain ⟨σm, h₁, h₂⟩ := h
      simp only [ACmd.writes, Bool.or_eq_false_iff] at hw
      exact Slot.same_trans (rel_same h₁ s hw.1 hs) (rel_same h₂ s hw.2 hs)
  | _, .ite b c₁ c₂ _, σ, _, h, s, hw, hs => by
      simp only [rel] at h
      simp only [ACmd.writes, Bool.or_eq_false_iff] at hw
      cases hb : evalBExpr b σ <;> rw [hb] at h
      · exact h.elim
      · rcases (h : (_ ∧ _) ∨ (_ ∧ _)) with ⟨-, h⟩ | ⟨-, h⟩
        · exact rel_same h s hw.1 hs
        · exact rel_same h s hw.2 hs
  | _, .whileDo _ _ c, _, _, h, s, hw, hs => frame_cover hU h.2.1 hw hs

/-- The frame of `c` holds along every step of `c` that `rel` admits. -/
theorem rel_frame {k : Ix} {c : ACmd} {σ σ' : State} (h : rel F Γ U V σ₀ k c σ σ') :
    Frame (frameAfter U c V) σ σ' := by
  rw [Frame_iff]
  intro s hs
  obtain ⟨hw, hm⟩ := frameAfter_mem hs
  exact rel_same hU h s hw hm

end

/-! ## 5. Relative completeness

The annotations that always work are the semantic ones:

* every procedure gets its **exact contract** (`ExactContracts`,
  `LHL/Logic/Contracts.lean`): the precondition "the body does not fault
  from this initial state", the postcondition "this exit is reachable
  from it";
* every loop gets its **weakest invariant** (`wkAnn`):
  `fun σ₀ σ => Safe F (whileDo b c) σ (Q σ₀)`, where `Q σ₀` is what must
  hold after the loop (computed backwards through the body; `σ₀` is the
  body's entry state, which is why invariants take it).  The frames the
  generator conjoins hold along the join relation (section 4); every
  procedure is annotated without the arity check (`arity := false`), so
  that a call with another number of arguments than the callee's
  parameters is met too.

The weakest annotation has no cut, so the statements about `vcj` follow
through `vcj_complete`. -/

/-- The weakest annotation of `c` against `Q` (a postcondition that may
    depend on the body's entry state `σ₀`): each loop's invariant is "the
    loop, from here, is safe for what must hold after it". -/
def wkAnn (F : ProcTable) : Cmd → (State → Exit → Prop) → ACmd
  | .skip, _ => .skip
  | .lassign x e, _ => .lassign x e
  | .gassign gx e, _ => .gassign gx e
  | .store ga idx val, _ => .store ga idx val
  | .havocL x, _ => .havocL x
  | .havocG gx, _ => .havocG gx
  | .assert b, _ => .assert b
  | .assume b, _ => .assume b
  | .ret, _ => .ret
  | .retv e, _ => .retv e
  | .call p args, _ => .call p args
  | .lcall x p args, _ => .lcall x p args
  | .seq c₁ c₂, Q =>
      .seq (wkAnn F c₁ fun σ₀ => onExit (fun σ => Safe F c₂ σ (Q σ₀)) (Q σ₀)) (wkAnn F c₂ Q)
  | .ite b c₁ c₂, Q => .ite b (wkAnn F c₁ Q) (wkAnn F c₂ Q) none
  | .whileDo b c, Q =>
      .whileDo (fun σ₀ σ => Safe F (.whileDo b c) σ (Q σ₀)) b
        (wkAnn F c fun σ₀ => onExit (fun σ => Safe F (.whileDo b c) σ (Q σ₀)) (Q σ₀))

theorem wkAnn_erase (F : ProcTable) : ∀ (c : Cmd) (Q : State → Exit → Prop),
    (wkAnn F c Q).erase = c
  | .skip, _ | .lassign .., _ | .gassign .., _ | .store .., _ | .havocL _, _
  | .havocG _, _ | .assert _, _ | .assume _, _ | .ret, _ | .retv _, _
  | .call .., _ | .lcall .., _ => rfl
  | .seq c₁ c₂, Q => by simp only [wkAnn, ACmd.erase, wkAnn_erase F c₁, wkAnn_erase F c₂]
  | .ite _ c₁ c₂, Q => by simp only [wkAnn, ACmd.erase, wkAnn_erase F c₁, wkAnn_erase F c₂]
  | .whileDo _ c, Q => by simp only [wkAnn, ACmd.erase, wkAnn_erase F c]

/-- The weakest annotation has no cut. -/
theorem wkAnn_cutFree (F : ProcTable) : ∀ (c : Cmd) (Q : State → Exit → Prop),
    (wkAnn F c Q).CutFree
  | .skip, _ | .lassign .., _ | .gassign .., _ | .store .., _ | .havocL _, _
  | .havocG _, _ | .assert _, _ | .assume _, _ | .ret, _ | .retv _, _
  | .call .., _ | .lcall .., _ => trivial
  | .seq c₁ c₂, _ => ⟨wkAnn_cutFree F c₁ _, wkAnn_cutFree F c₂ _⟩
  | .ite _ c₁ c₂, _ => ⟨rfl, wkAnn_cutFree F c₁ _, wkAnn_cutFree F c₂ _⟩
  | .whileDo _ c, _ => wkAnn_cutFree F c _

/-- The weakest annotation, as an invariant and cut list overlay on `c`. -/
theorem annot_wkAnn (F : ProcTable) (c : Cmd) (Q : State → Exit → Prop) :
    annot c (wkAnn F c Q).invs (wkAnn F c Q).cuts = wkAnn F c Q := by
  have h := ACmd.annot_invs (wkAnn F c Q)
  rwa [wkAnn_erase] at h

section
variable {F : ProcTable} {c : Cmd} {σ : State} {Q : Exit → Prop}

theorem safe_out (h : Safe F c σ Q) {e : Exit} (hb : BigStep F c σ (.ok e)) : Q e := by
  obtain ⟨_, he, hq⟩ := h _ hb
  cases he
  exact hq

theorem safe_noerr (h : Safe F c σ Q) {k : Fault} (hb : BigStep F c σ (.error k)) : False := by
  obtain ⟨_, he, _⟩ := h _ hb
  cases he

end

/-- **Relative completeness, for commands.**  Under contracts that are
    exact for every defined procedure, a command that is safe for
    `Q σ₀` from `σ` has valid conditions in its weakest annotation. -/
theorem vc_complete {F : ProcTable} {Γ : Contracts}
    (hΓ : ∀ p proc, F p = some proc → Γ p = ExactContracts F p)
    {U V : List Slot} (hU : ∀ s ∈ U, s.isGlobal = true) :
    ∀ (c : Cmd) (Q : State → Exit → Prop) (σ₀ σ : State),
      Safe F c σ (Q σ₀) → vc F Γ U V σ₀ (wkAnn F c Q) (Q σ₀) σ := by
  intro c
  induction c with
  | skip => intro Q σ₀ σ h; exact safe_out h .skip
  | lassign x e =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      cases hv : evalExpr e σ with
      | error k => exact safe_noerr h (.lassign_err hv)
      | ok v => exact safe_out h (.lassign_ok hv)
  | gassign gx e =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      cases hv : evalExpr e σ with
      | error k => exact safe_noerr h (.gassign_err hv)
      | ok v => exact safe_out h (.gassign_ok hv)
  | store ga idx val =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      cases hi : evalExpr idx σ with
      | error k => exact safe_noerr h (.store_err_idx hi)
      | ok i =>
          cases hv : evalExpr val σ with
          | error k => exact safe_noerr h (.store_err_val hi hv)
          | ok v =>
              by_cases hb : 0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length
              · exact ⟨hb, safe_out h (.store_ok hi hv hb.1 hb.2)⟩
              · exact (safe_noerr h (.store_oob hi hv hb)).elim
  | havocL x => intro Q σ₀ σ h v; exact safe_out h (.havocL v)
  | havocG gx => intro Q σ₀ σ h v; exact safe_out h (.havocG v)
  | assert b =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      cases hb : evalBExpr b σ with
      | error k => exact safe_noerr h (.assert_err hb)
      | ok bv =>
          cases bv with
          | false => exact (safe_noerr h (.assert_false hb)).elim
          | true => exact ⟨rfl, safe_out h (.assert_ok hb)⟩
  | assume b =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      cases hb : evalBExpr b σ with
      | error k => exact safe_noerr h (.assume_err hb)
      | ok bv =>
          intro hbv
          subst hbv
          exact safe_out h (.assume_ok hb)
  | ret => intro Q σ₀ σ h; exact safe_out h .ret
  | retv e =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      cases hv : evalExpr e σ with
      | error k => exact safe_noerr h (.retv_err hv)
      | ok v => exact safe_out h (.retv_ok hv)
  | call p args =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      cases ha : evalArgs args σ with
      | error k => exact safe_noerr h (.call_err_args ha)
      | ok vs =>
          cases hF : F p with
          | none => exact (safe_noerr h (.call_undef ha hF)).elim
          | some proc =>
              simp only [OkThen, callVC, hΓ p proc hF, Lbl, Hyp, hF, Option.isSome_some, true_and]
              refine ⟨fun proc' hp' o ho => ?_, fun e ⟨proc', hp', he⟩ => ?_⟩
              · rw [hF] at hp'; cases hp'
                cases o with
                | error k => exact (safe_noerr h (.call_err_body ha hF ho)).elim
                | ok e => exact ⟨e, rfl, trivial⟩
              · rw [hF] at hp'; cases hp'
                exact safe_out h (.call_ok ha hF he)
  | lcall x p args =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      cases ha : evalArgs args σ with
      | error k => exact safe_noerr h (.lcall_err_args ha)
      | ok vs =>
          cases hF : F p with
          | none => exact (safe_noerr h (.lcall_undef ha hF)).elim
          | some proc =>
              simp only [OkThen, callVC, hΓ p proc hF, Lbl, Hyp, hF, Option.isSome_some, true_and]
              refine ⟨fun proc' hp' o ho => ?_, fun e ⟨proc', hp', he⟩ => ?_⟩
              · rw [hF] at hp'; cases hp'
                cases o with
                | error k => exact (safe_noerr h (.lcall_err_body ha hF ho)).elim
                | ok e => exact ⟨e, rfl, trivial⟩
              · rw [hF] at hp'; cases hp'
                cases e with
                | ok σ' => exact safe_noerr h (.lcall_noval ha hF he rfl)
                | ret mv σ' =>
                    cases mv with
                    | none => exact safe_noerr h (.lcall_noval ha hF he rfl)
                    | some v => exact safe_out h (.lcall_ok ha hF he)
  | seq c₁ c₂ ih₁ ih₂ =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      have h₁ : Safe F c₁ σ (onExit (fun σ' => Safe F c₂ σ' (Q σ₀)) (Q σ₀)) := by
        intro o ho
        cases o with
        | error k => exact (safe_noerr h (.seq_err ho)).elim
        | ok e =>
            cases e with
            | ok σ' => exact ⟨_, rfl, fun o' ho' => h o' (.seq_ok ho ho')⟩
            | ret mv σ' => exact ⟨_, rfl, safe_out h (.seq_ret ho)⟩
      exact vc_mono _ (onExit_mono (fun σ' hs => ih₂ Q σ₀ σ' hs) (fun _ x => x))
        (ih₁ _ σ₀ σ h₁)
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      cases hb : evalBExpr b σ with
      | error k => exact safe_noerr h (.ite_err hb)
      | ok bv =>
          refine ⟨fun hbv => ?_, fun hbv => ?_⟩
          · subst hbv
            exact ih₁ Q σ₀ σ fun o ho => h o (.ite_true hb ho)
          · subst hbv
            exact ih₂ Q σ₀ σ fun o ho => h o (.ite_false hb ho)
  | whileDo b c ih =>
      intro Q σ₀ σ h
      simp only [wkAnn, vc]
      refine ⟨h, fun σ' hs hf => ?_⟩
      cases hb : evalBExpr b σ' with
      | error k => exact safe_noerr hs (.while_err hb)
      | ok bv =>
          cases bv with
          | false =>
              exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => safe_out hs (.while_false hb)⟩
          | true =>
              refine ⟨fun _ => ?_, fun h => nomatch h⟩
              have hbody : Safe F c σ'
                  (onExit (fun σ => Safe F (.whileDo b c) σ (Q σ₀)) (Q σ₀)) := by
                intro o ho
                cases o with
                | error k => exact (safe_noerr hs (.while_true_err hb ho)).elim
                | ok e =>
                    cases e with
                    | ok σ'' => exact ⟨_, rfl, fun o' ho' => hs o' (.while_true_ok hb ho ho')⟩
                    | ret mv σ'' => exact ⟨_, rfl, safe_out hs (.while_true_ret hb ho)⟩
              -- the body's conditions, then the loop's frame on every state
              -- they lead to (`rel_frame`)
              have hc := ih (fun σ₀ => onExit (fun σ => Safe F (.whileDo b c) σ (Q σ₀)) (Q σ₀))
                σ₀ σ' hbody
              obtain ⟨h1, h2⟩ := (vc_decomp Ix.zero _ _ _ σ').1 hc
              exact (vc_decomp Ix.zero _ _ _ σ').2
                ⟨h1, fun σ'' hr => ⟨h2 σ'' hr, Frame.trans hf (rel_frame hU hr)⟩⟩

/-! ### The exact annotations are valid -/

/-- The exact annotation of procedure `p` with body `proc`: its exact
    contract (without the arity check), and the weakest invariants of the
    body against the exact postcondition. -/
def exactAnn (F : ProcTable) (p : PName) (proc : Proc) : ProcAnn where
  spec := ExactContracts F p
  invs := (wkAnn F proc.body fun σ₀ e => BigStep F proc.body σ₀ (.ok e)).invs
  cuts := (wkAnn F proc.body fun σ₀ e => BigStep F proc.body σ₀ (.ok e)).cuts
  arity := false

/-- The exact annotations of a program: every procedure listed with its
    exact annotation, so that every body is checked by the generator. -/
def exactAnns (prog : Program) : Annots :=
  prog.procs.map fun x => (x.1, exactAnn prog.table x.1 x.2)

/-- Under a table exact on every defined procedure, a body meets the
    conditions of its exact annotation. -/
theorem exactAnn_procVC {F : ProcTable} {U : List Slot} (hU : ∀ s ∈ U, s.isGlobal = true)
    {A : Annots}
    (hA : ∀ q proc', F q = some proc' → annContracts F A q = ExactContracts F q)
    {p : PName} {proc : Proc} (hF : F p = some proc) : ProcVC F U A p (exactAnn F p proc) := by
  intro proc' hF' i hpre _
  rw [hF] at hF'; cases hF'
  simp only [exactAnn, InProc] at hpre ⊢
  rw [annot_wkAnn]
  refine vcj_complete _ _ (wkAnn_cutFree _ _ _) _ _ _ ((vc_congr (onExit_self _)).2 ?_)
  have hc := vc_complete (Γ := annContracts F A) (V := entryFrame proc) hA hU proc.body
    (fun σ₀ e => BigStep F proc.body σ₀ (.ok e)) (calleeEntry i.1 proc i.2)
    (calleeEntry i.1 proc i.2)
    (exact_holds hF hpre |>.conseq fun e ⟨proc', hp', he⟩ => by
      rw [hF] at hp'; cases hp'; exact he)
  exact vc_mono _ (fun e he => ⟨proc, hF, he⟩) hc

theorem findAnn_map (f : PName → Proc → ProcAnn) (l : List (PName × Proc)) (p : PName) :
    findAnn (l.map fun x => (x.1, f x.1 x.2)) p = (findProc l p).map (f p) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨p', proc⟩ := hd
      simp only [List.map_cons, findAnn, findProc]
      by_cases h : p' = p
      · subst h; simp
      · simp [h, ih]

theorem findAnn_exactAnns (prog : Program) (p : PName) :
    findAnn (exactAnns prog) p = (prog.table p).map (exactAnn prog.table p) :=
  findAnn_map _ _ _

/-- The exact annotations of a program give the exact contract of every
    defined procedure. -/
theorem annContracts_exactAnns (prog : Program) :
    ∀ q proc, prog.table q = some proc →
      annContracts prog.table (exactAnns prog) q = ExactContracts prog.table q := by
  intro q proc hq
  rw [annContracts_some (a := exactAnn prog.table q proc)]
  · simp [ProcAnn.contract, exactAnn]
  · rw [findAnn_exactAnns, hq]; rfl

/-- The exact annotations of a program meet all their conditions. -/
theorem exactAnns_procsVC (prog : Program) : ProcsVC prog (exactAnns prog) := by
  intro x _ hx
  rw [findAnn_exactAnns] at hx
  cases hF : prog.table x.1 with
  | none => rw [hF] at hx; cases hx
  | some proc =>
      rw [hF] at hx
      rw [← Option.some.inj hx]
      exact exactAnn_procVC (globalSlots_global prog) (annContracts_exactAnns prog) hF

/-! ### Completeness theorems -/

/-- **Commands.**  `c` is safe for `Q σ` from every `σ` satisfying `P`
    iff some annotation of `c` has valid conditions there, under the
    exact contracts (which hold semantically: `exact_discharged`). -/
theorem triple_iff (F : ProcTable) (P : Assn) (c : Cmd) (Q : State → Exit → Prop) :
    (∀ σ, P σ → Safe F c σ (Q σ)) ↔
      ∃ ac : ACmd, ac.erase = c ∧ ∀ σ, P σ → vc F (ExactContracts F) [] [] σ ac (Q σ) σ := by
  constructor
  · intro h
    exact ⟨wkAnn F c Q, wkAnn_erase F c Q, fun σ hP =>
      vc_complete (fun _ _ _ => rfl) (by simp) c Q σ σ (h σ hP)⟩
  · rintro ⟨ac, hE, h⟩ σ hP
    exact vc_sound_discharged (exact_discharged F) hE (h σ hP)

/-- **Procedures.**  Procedure `p` of a program satisfies `s` iff there
    are annotations whose listed bodies meet their conditions and whose
    contract for `p` adapts to `s`. -/
theorem procHolds_iff (s : Contract) (prog : Program) (p : PName) :
    ProcHolds s prog.table p ↔ ∃ A : Annots, ProcsVC prog A ∧ AdaptVC prog.table A p s := by
  constructor
  · rintro ⟨proc, hF, h⟩
    refine ⟨exactAnns prog, exactAnns_procsVC prog, proc, hF, fun i hlen hpre => ?_⟩
    rw [annContracts_exactAnns prog p proc hF]
    exact exact_of_safe hF (h i hlen hpre)
  · rintro ⟨A, hT, hA⟩
    exact procHolds_of_vc hT hA

/-- **Programs, through `main`'s contract.** -/
theorem holds_iff (s : Spec) (prog : Program) :
    Holds s prog ↔ ∃ A : Annots, ProgramVC prog A s := by
  constructor
  · rintro ⟨proc, hF, h⟩
    have hF' : prog.table prog.main = some proc := hF
    refine ⟨exactAnns prog, exactAnns_procsVC prog, by simp [hF'], fun σ₀ hσ₀ hpre => ?_⟩
    rw [annContracts_exactAnns prog _ proc hF']
    have hs : Safe prog.table proc.body (calleeEntry σ₀.glob proc []) (s.post σ₀) := by
      rw [calleeEntry_of_entry hσ₀]; exact h σ₀ hσ₀ hpre
    exact exact_of_safe (i := (σ₀.glob, [])) hF' hs
  · rintro ⟨A, h⟩
    exact holds_of_vc h

/-- **Programs, direct form.**  A program satisfies `s` iff there are
    annotations whose listed bodies meet their conditions, and invariants
    and cuts for `main`'s body with which it meets `s` directly
    (`MainVC`). -/
theorem holds_iff_main (s : Spec) (prog : Program) :
    Holds s prog ↔
      ∃ (A : Annots) (invs : List Inv) (cuts : List (Option Inv)),
        ProcsVC prog A ∧ MainVC prog A s invs cuts := by
  constructor
  · rintro ⟨proc, hF, h⟩
    refine ⟨exactAnns prog,
      (wkAnn prog.table proc.body s.post).invs, (wkAnn prog.table proc.body s.post).cuts,
      exactAnns_procsVC prog, proc, hF, fun σ₀ hσ₀ hpre => ?_⟩
    rw [annot_wkAnn]
    exact vcj_complete _ _ (wkAnn_cutFree _ _ _) _ _ _ ((vc_congr (onExit_self _)).2
      (vc_complete (annContracts_exactAnns prog) (globalSlots_global prog) proc.body
        s.post σ₀ σ₀ (h σ₀ hσ₀ hpre)))
  · rintro ⟨A, invs, cuts, hprocs, hmain⟩
    exact holds_of_mainVC hprocs hmain

/-! ## 6. The task statement -/

/-- **A program has a vcgen proof iff it holds.** -/
theorem programProvable_iff_holds (S : Spec) (P : Program) : ProgramProvable S P ↔ Holds S P := by
  rw [holds_iff_main]
  constructor
  · rintro ⟨A, invs, cuts, h₁, h₂⟩
    exact ⟨A, invs, cuts, h₁, h₂⟩
  · rintro ⟨A, invs, cuts, h₁, h₂⟩
    exact ⟨A, invs, cuts, h₁, h₂⟩

/-- Soundness of the task statement. -/
theorem holds_of_programProvable {S : Spec} {P : Program} (h : ProgramProvable S P) :
    Holds S P :=
  (programProvable_iff_holds S P).1 h

end LHL.Vcgen
