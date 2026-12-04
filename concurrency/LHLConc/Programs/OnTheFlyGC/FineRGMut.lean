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
  The rely-guarantee triple of the mutator, for the fine-grained solution
  (`FineRGDefs.lean`), on the pattern of `CoarseRGMut.lean`, whose
  derivations of the atomic bodies it reuses (`CoarseRG.shadePrev_wp`,
  `CoarseRG.redirectIf_wp`).  Ported from Leanified's `FineRGMut.lean`.

  ## Assertions

  `I` throughout.  Before `pn := 0` the ghost is `((NIL, left), false)`
  (`MutPre`), after it also `pn = NIL` (`Init1`).  `ps := 0` is an M2.2
  that does nothing (the memory unchanged, the ghost pending), so from
  then on, and as the loop invariant, the ghost is the edge the locals
  name, pending (`Loop`).  After M2.1 it is that edge, not pending
  (`Mid`), which the `havoc`s of `n`, `s`, `t` keep.  Each is stable under
  `Gc`, which keeps the ghost and `Inv`.

  ## The atomic steps

  M2.1 (`shadePrev`): the last edge's target shaded, `MutAct`'s first
  case.  M2.2 (`redirectIfOk`): with `reachCode_wp` for the marking, a
  valid choice redirected and remembered as the last edge, `MutAct`'s
  second case, or nothing done to the memory, its third.
-/
import LHLConc.Programs.OnTheFlyGC.FineRGDefs
import LHLConc.Programs.OnTheFlyGC.CoarseRGMut

namespace LHL.Conc.Programs.OnTheFlyGC.FineRG

open LHL LHL.Conc LHL.Conc.RG LHL.WP
open Graph (Mem Reachable Edge cellN)
open CoarseRG (last)

/-! ## Assertions -/

/-- After `pn := 0`. -/
def Init1 : GAssn Gh := fun g σ => I g σ ∧ g = ((NIL, false), false) ∧ σ.loc "pn" = NIL

/-- The loop invariant: the ghost is the edge the locals name, pending. -/
def Loop : GAssn Gh := fun g σ => I g σ ∧ g = (last σ.loc, true)

/-- After M2.1: the ghost is the edge the locals name, not pending. -/
def Mid : GAssn Gh := fun g σ => I g σ ∧ g = (last σ.loc, false)

theorem mutPre_stable : Stable Gc MutPre := by
  rintro g σ g' γ' ⟨hI, hg⟩ ⟨rfl, -, -, -, -, hII⟩
  exact ⟨hII hI, hg⟩

theorem init1_stable : Stable Gc Init1 := by
  rintro g σ g' γ' ⟨hI, hg, hpn⟩ ⟨rfl, -, -, -, -, hII⟩
  exact ⟨hII hI, hg, hpn⟩

theorem loop_stable : Stable Gc Loop := by
  rintro g σ g' γ' ⟨hI, hg⟩ ⟨rfl, -, -, -, -, hII⟩
  exact ⟨hII hI, hg⟩

theorem mid_stable : Stable Gc Mid := by
  rintro g σ g' γ' ⟨hI, hg⟩ ⟨rfl, -, -, -, -, hII⟩
  exact ⟨hII hI, hg⟩

/-! ## M2.1 -/

theorem m21_post {F : ProcTable} {g : Gh} {σ : State} (h : Loop g σ) :
    AtomicPost F Gm shadePrev Mid (fun _ => Never) g σ := by
  obtain ⟨hI, rfl⟩ := h
  have hb := hI.1
  have hx : (Mem.of σ.glob).node ((Mem.of σ.glob).tgt (last σ.loc)) :=
    (Reachable.step _ hI.2).node hb.wf
  refine atomicPost_of_wp (CoarseRG.shadePrev_wp hb hI.2) fun τ hτ => ?_
  subst hτ
  generalize hxd : (Mem.of σ.glob).tgt (last σ.loc) = x at hx
  have hxl : x.toNat < ((σ.updLocal "u" x).glob.arrs "col").length := col_bound hb hx
  have hm := of_shadeSt hx.1 hxl
  have hB := base_shadeSt (σ := σ.updLocal "u" x) hb hx.1 hxl
  have hlast : last (shadeSt (σ.updLocal "u" x) x).loc = last σ.loc := by simp [last, upd]
  have hI' : I (last σ.loc, false) (shadeSt (σ.updLocal "u" x) x) :=
    ⟨hB, by rw [hm]; exact Graph.reachable_shade.2 hI.2⟩
  refine ⟨_, .of_gu ⟨.inl ⟨rfl, by rw [hm, ← hxd]; rfl, rfl⟩, shadeSt_arrs (by decide),
    by simp, by simp, fun _ => hI'⟩, hI', by rw [hlast]⟩

/-! ## M2.2 -/

/-- M2.2's effect on the memory and the mutator's last edge: a valid
    choice redirected and remembered as the last edge, or nothing. -/
def M22Post (m : Mem) (ℓ : Var → Int) (m' : Mem) (ℓ' : Var → Int) : Prop :=
  (Reachable m (ℓ' "pn") ∧ Reachable m (ℓ "t") ∧ m' = m.redirect (last ℓ') (ℓ "t")) ∨
    (m' = m ∧ last ℓ' = last ℓ)

/-- The atomic M2.2 from the mutator's view: every run that ends leaves
    `Base`, `M`, `R` and `creach` unchanged, and the memory changed as
    `M22Post` says. -/
theorem m22_wp {F : ProcTable} {Γ : Contracts} {σ₁ : State} (hb₁ : Base σ₁.glob) :
    WpD F Γ redirectIfOk (okOnly fun τ => Base τ.glob ∧
      τ.glob.arrs "creach" = σ₁.glob.arrs "creach" ∧ τ.glob.vars = σ₁.glob.vars ∧
      M22Post (Mem.of σ₁.glob) σ₁.loc (Mem.of τ.glob) τ.loc) σ₁ := by
  unfold redirectIfOk
  refine WpD.seq_ok (ReachCode.reachCode_wp (by decide) (by decide) hb₁.wf
    ⟨hb₁.lenLeft, hb₁.lenRight, hb₁.lenMreach⟩) fun τ ⟨hτ, hloc⟩ => ?_
  have hmτ : Mem.of τ.glob = Mem.of σ₁.glob := by
    rw [hτ]; exact Graph.of_store_other (by decide) (by decide) (by decide)
  have hvτ : τ.glob.vars = σ₁.glob.vars := by rw [hτ]; rfl
  have hcτ : τ.glob.arrs "creach" = σ₁.glob.arrs "creach" := by
    rw [hτ]; simp [ReachCode.reachGlob, upd]
  have hlτ : ∀ a, (τ.glob.arrs a).length = (σ₁.glob.arrs a).length := fun a => by
    rw [hτ]; simp only [ReachCode.reachGlob, upd]
    split
    · subst a; simp [ReachCode.reachMarks, hb₁.lenMreach]
    · rfl
  have hbτ : Base τ.glob := hb₁.of (by rw [hmτ]; exact hb₁.wf) (by rw [hmτ]; exact hb₁.colOk)
    (by rw [hτ]; rfl) hlτ
  have hmark : ∀ j, 0 ≤ j → j < τ.glob.vars "M" →
      (Reachable (Mem.of σ₁.glob) j → cellN τ.glob "mreach" j = 1) ∧
        (¬ Reachable (Mem.of σ₁.glob) j → cellN τ.glob "mreach" j = 0) := by
    intro j h0 h1
    rw [hτ] at h1 ⊢
    have h1' : j.toNat < (σ₁.glob.vars "M").toNat := by simp [ReachCode.reachGlob] at h1; omega
    constructor <;> intro hr <;>
      simp [cellN, h0, ReachCode.reachGlob, upd, ReachCode.reachMarks, h1', Int.toNat_of_nonneg h0,
        hr]
  refine (CoarseRG.redirectIf_wp hbτ (by rw [hmτ]) hmark).okOnly_mono ?_
  rintro τ' ⟨hv', hl', hc', hloc', hcase⟩
  have hlocτ : ∀ y : Var, y ≠ "rj" → y ≠ "rr" → τ.loc y = σ₁.loc y := hloc
  have hpost : M22Post (Mem.of σ₁.glob) σ₁.loc (Mem.of τ'.glob) τ'.loc := by
    rw [hmτ] at hcase
    rcases hcase with ⟨r1, r2, hm, hpn', hps'⟩ | rfl
    · have hn := hlocτ "n" (by decide) (by decide)
      have hs := hlocτ "s" (by decide) (by decide)
      have ht := hlocτ "t" (by decide) (by decide)
      refine .inl ⟨by rw [hpn', hn]; rw [hn] at r1; exact r1, by rw [ht] at r2; exact r2, ?_⟩
      rw [hm]; simp only [last, hpn', hps', hn, hs, ht]
    · refine .inr ⟨hmτ, ?_⟩
      simp only [last, hlocτ "pn" (by decide) (by decide), hlocτ "ps" (by decide) (by decide)]
  have hwf : (Mem.of τ'.glob).WF := by
    rcases hpost with ⟨-, ht, hm⟩ | ⟨hm, -⟩
    · rw [hm]; exact Graph.WF.redirect hb₁.wf (by simpa [Mem.node] using ht.node hb₁.wf)
    · rw [hm]; exact hb₁.wf
  have hcol : (Mem.of τ'.glob).ColOk := by
    rcases hpost with ⟨-, -, hm⟩ | ⟨hm, -⟩
    · rw [hm]; exact Graph.ColOk.redirect hb₁.colOk _ _
    · rw [hm]; exact hb₁.colOk
  exact ⟨hbτ.of hwf hcol (by rw [hv']) hl', by rw [hc', hcτ], by rw [hv', hvτ], hpost⟩

theorem m22_post {F : ProcTable} {g : Gh} {σ : State} (h : Mid g σ) :
    AtomicPost F Gm redirectIfOk Loop (fun _ => Never) g σ := by
  obtain ⟨hI, rfl⟩ := h
  refine atomicPost_of_wp (m22_wp hI.1) fun τ ⟨hB, hcr, hv, hpost⟩ => ?_
  have hM : τ.glob.vars "M" = σ.glob.vars "M" := by rw [hv]
  have hR : τ.glob.vars "R" = σ.glob.vars "R" := by rw [hv]
  rcases hpost with ⟨hn, ht, hm⟩ | ⟨hm, hlast⟩
  · have hI' : I (last τ.loc, true) τ :=
      ⟨hB, by rw [hm]; exact Graph.Reachable.redirect_src (e := last τ.loc) hn⟩
    exact ⟨_, .of_gu ⟨.inr (.inl ⟨rfl, last τ.loc, σ.loc "t", hn, ht, hm, rfl⟩), hcr, hM, hR,
      fun _ => hI'⟩, hI', rfl⟩
  · have hI' : I (last τ.loc, true) τ := ⟨hB, by rw [hm, hlast]; exact hI.2⟩
    exact ⟨_, .of_gu ⟨.inr (.inr ⟨rfl, hm, by rw [hlast]⟩), hcr, hM, hR, fun _ => hI'⟩, hI', rfl⟩

/-! ## The mutator -/

theorem mutator_rg {F : ProcTable} {Γ : RGTable Gh} :
    Triple F Γ Gc Gm MutPre mutatorFine Never (fun _ => Never) := by
  refine Triple.seq (M := Loop) ?_ ?_
  · refine Triple.seq (M := Init1) ?_ ?_
    · refine Triple.lassign mutPre_stable fun g σ ⟨hI, hg⟩ => ⟨NIL, rfl, g, .updLocal, ?_⟩
      exact ⟨hI, hg, by simp [upd]⟩
    · refine Triple.lassign init1_stable fun g σ ⟨hI, hg, hpn⟩ =>
        ⟨0, rfl, ((NIL, false), true), .of_gu ?_, ?_⟩
      · subst hg
        exact ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), rfl, rfl, rfl, fun h => h⟩
      · subst hg
        exact ⟨hI, by simp [last, upd, hpn]⟩
  · refine Triple.whileDo (P₁ := Loop) loop_stable (fun g σ hp => ⟨true, rfl, fun _ => hp, nofun⟩) ?_
    refine Triple.seq (M := Mid)
      (Triple.atomic loop_stable (fun _ _ => Stable.const _) fun g σ h => m21_post h) ?_
    refine Triple.seq (M := Mid) ?_
      (Triple.atomic mid_stable (fun _ _ => Stable.const _) fun g σ h => m22_post h)
    have hv : ∀ x : Var, x ≠ "pn" → x ≠ "ps" →
        Triple F Γ Gc Gm Mid (.basic (.havocL x)) Mid (fun _ => Never) := by
      intro x hpn hps
      refine Triple.havocL mid_stable fun g σ ⟨hI, hg⟩ v => ⟨g, .updLocal, hI, ?_⟩
      simp [hg, last, upd, Ne.symm hpn, Ne.symm hps]
    exact Triple.seq (hv "n" (by decide) (by decide))
      (Triple.seq (hv "s" (by decide) (by decide)) (hv "t" (by decide) (by decide)))

end LHL.Conc.Programs.OnTheFlyGC.FineRG
