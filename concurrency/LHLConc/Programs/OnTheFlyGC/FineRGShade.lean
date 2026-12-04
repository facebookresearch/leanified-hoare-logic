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
  The rely-guarantee triple of the collector's shading of the roots, for
  the fine-grained solution (`FineRGDefs.lean`): the program and the
  assertions of `CoarseRGShade.lean`, only the rely (`Gm`, `MutAct`)
  differs.  Ported from Leanified's `FineRGShade.lean`.

  `i := 0; while i < R do (⟨shade i⟩; i := i + 1)`, with the semantic
  proof's clauses for these points as assertions: the invariant, no node
  black, `0 ≤ i ≤ R` and the roots below `i` not white (`ShInv`); in the
  body, `i < R` (`ShBody`), and after the shade the roots below `i + 1`
  not white (`ShMid`).  At the exit `i = R`, so every root is shaded.

  The mutator's steps (`Gm`) only shade, redirect or do nothing
  (`MutAct`): no node becomes black or white, `M` and `R` stay, so every assertion is stable
  (`gm_env`).  The atomic shade of a white root keeps the ghost and
  reachability (`Graph.reachable_shade`), hence `Gc`.
-/
import LHLConc.Programs.OnTheFlyGC.FineRGDefs

namespace LHL.Conc.Programs.OnTheFlyGC.FineRG

open LHL LHL.Conc LHL.Conc.RG LHL.WP
open Graph (Mem Reachable Edge cellN)

/-! ## The mutator's steps -/

/-- A mutator action keeps `M` and `R`, and makes no node black or white. -/
theorem MutAct.col {m m' : Mem} {g g' : Gh} (h : MutAct m g m' g') :
    m'.M = m.M ∧ m'.R = m.R ∧ (∀ x, m'.col x = black → m.col x = black) ∧
      (∀ x, m'.col x = white → m.col x = white) := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, e, t, -, -, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact ⟨by simp, by simp, fun _ => Graph.Mem.black_of_shade, fun _ => Graph.Mem.white_of_shade⟩
  · exact ⟨by simp, by simp, fun _ h => by simpa using h, fun _ h => by simpa using h⟩
  · exact ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩

/-- A mutator step, seen by the collector: `Inv` kept, no node made black
    or white, `M` and `R` kept. -/
theorem gm_env {g g' : Gh} {γ γ' : GlobalState} (hI : Inv g γ) (h : Gm g γ g' γ') :
    Inv g' γ' ∧ (∀ x, (Mem.of γ').col x = black → (Mem.of γ).col x = black) ∧
      (∀ x, (Mem.of γ').col x = white → (Mem.of γ).col x = white) ∧
      (Mem.of γ').M = (Mem.of γ).M ∧ (Mem.of γ').R = (Mem.of γ).R := by
  obtain ⟨hm2, -, -, -, hII⟩ := h
  obtain ⟨hMm, hRm, hbl, hwh⟩ := MutAct.col hm2
  exact ⟨hII hI, hbl, hwh, hMm, hRm⟩

theorem noBlack_env {m m' : Mem} (hM : m'.M = m.M)
    (hbl : ∀ x, m'.col x = black → m.col x = black) (h : NoBlack m) : NoBlack m' :=
  fun j hj hb => h j ⟨hj.1, by rw [← hM]; exact hj.2⟩ (hbl j hb)

/-! ## The assertions -/

/-- `I`, no node black, a bound on `i`, and the roots below `n i` shaded. -/
def ShAsn (p : Int → Int → Prop) (n : Int → Int) : GAssn Gh := fun g σ =>
  I g σ ∧ NoBlack (Mem.of σ.glob) ∧ p (σ.loc "i") (Mem.of σ.glob).R ∧
    RootsBelow (Mem.of σ.glob) (n (σ.loc "i"))

/-- Before the loop test. -/
abbrev ShInv : GAssn Gh := ShAsn (fun i r => 0 ≤ i ∧ i ≤ r) id

/-- Before `⟨shade i⟩`. -/
abbrev ShBody : GAssn Gh := ShAsn (fun i r => 0 ≤ i ∧ i < r) id

/-- After `⟨shade i⟩`. -/
abbrev ShMid : GAssn Gh := ShAsn (fun i r => 0 ≤ i ∧ i < r) (· + 1)

/-! ## Stability under the mutator -/

theorem shAsn_stable (p : Int → Int → Prop) (n : Int → Int) : Stable Gm (ShAsn p n) := by
  intro g σ g' γ' ⟨hI, hnb, hp, hrb⟩ h
  obtain ⟨hI', hbl, hwh, hM, hR⟩ := gm_env hI h
  refine ⟨hI', noBlack_env hM hbl hnb, ?_, fun j h0 hj hw => hrb j h0 hj (hwh j hw)⟩
  show p (σ.loc "i") (Mem.of γ').R
  rw [hR]; exact hp

theorem colPre_stable : Stable Gm ColPre := by
  intro g σ g' γ' ⟨hI, hnb⟩ h
  obtain ⟨hI', hbl, -, hM, -⟩ := gm_env hI h
  exact ⟨hI', noBlack_env hM hbl hnb⟩

/-! ## The atomic shade -/

/-- `⟨shade i⟩`, `i` a root: the root is no longer white, nothing became
    black. -/
theorem shade_step {F : ProcTable} {g : Gh} {σ : State} (h : ShBody g σ) :
    AtomicPost F Gc (shade (V "i")) ShMid (fun _ => Never) g σ := by
  obtain ⟨hI, hnb, ⟨hi0, hiR⟩, hrb⟩ := h
  have hb := hI.1
  have hRM : (Mem.of σ.glob).R ≤ (Mem.of σ.glob).M := hb.wf.2.1
  have hn : (Mem.of σ.glob).node (σ.loc "i") := ⟨hi0, by omega⟩
  have hl := col_bound hb hn
  refine atomicPost_of_wp (shade_wp rfl hi0 hl) fun τ hτ => ?_
  subst hτ
  have hof := of_shadeSt hi0 hl
  have hb' := base_shadeSt hb hi0 hl
  have hreach : ∀ x, Reachable (Mem.of σ.glob) x → Reachable (Mem.of (shadeSt σ (σ.loc "i")).glob) x :=
    fun x hx => by rw [hof]; exact Graph.reachable_shade.2 hx
  have hI' : I g (shadeSt σ (σ.loc "i")) := ⟨hb', hreach _ hI.2⟩
  refine ⟨g, .of_gu (Gc.intro hb' hreach (shadeSt_arrs (by decide)) (by simp) (by simp)), hI', ?_,
    ?_, ?_⟩
  · rw [hof]
    exact fun j hj hbk => hnb j (by simpa [Mem.node] using hj) (Graph.Mem.black_of_shade hbk)
  · show 0 ≤ (shadeSt σ (σ.loc "i")).loc "i" ∧ _
    rw [hof, shadeSt_loc]; simp only [Graph.Mem.R_shade]; exact ⟨hi0, hiR⟩
  · show RootsBelow _ ((shadeSt σ (σ.loc "i")).loc "i" + 1)
    rw [hof, shadeSt_loc]
    intro j h0 hj
    by_cases hji : j = σ.loc "i"
    · rw [hji]; exact Graph.Mem.col_shade_self
    · rw [Graph.Mem.col_shade_of_ne_white (hrb j h0 (by simp; omega))]
      exact hrb j h0 (by simp; omega)

/-! ## The triple -/

theorem shade_rg {F : ProcTable} {Γ : RGTable Gh} :
    Triple F Γ Gm Gc ColPre shadeRoots Shaded (fun _ => Never) := by
  unfold shadeRoots
  refine Triple.seq (M := ShInv) ?_ ?_
  · refine Triple.lassign colPre_stable fun g σ ⟨hI, hnb⟩ => ⟨0, rfl, g, .updLocal, ?_⟩
    have hR : 2 ≤ σ.glob.vars "R" := hI.1.wf.1
    refine ⟨hI, hnb, ?_, ?_⟩
    · simp [upd]; omega
    · simp only [loc_updLocal, upd, ite_true, id]
      exact fun _ h0 hj => absurd hj (by omega)
  · refine Triple.whileDo (P₁ := ShBody) (shAsn_stable _ _)
      (fun g σ h => ⟨_, eval_lt rfl rfl, fun hv => ?_, fun hv => ?_⟩) ?_
    · obtain ⟨hI, hnb, ⟨hi0, _⟩, hrb⟩ := h
      simp at hv
      exact ⟨hI, hnb, ⟨hi0, hv⟩, hrb⟩
    · obtain ⟨hI, hnb, ⟨_, hiR⟩, hrb⟩ := h
      simp at hv
      refine ⟨hI, hnb, fun j hj hw => hrb j hj.1 ?_ hw⟩
      have := hj.2
      simp only [id, Mem.of_R] at this ⊢
      omega
    · refine Triple.seq (M := ShMid)
        (Triple.atomic (shAsn_stable _ _) (fun _ _ => Stable.const _) fun g σ h => shade_step h) ?_
      refine Triple.lassign (shAsn_stable _ _) fun g σ ⟨hI, hnb, ⟨hi0, hiR⟩, hrb⟩ =>
        ⟨σ.loc "i" + 1, rfl, g, .updLocal, hI, hnb, ?_, ?_⟩
      · simp [upd] at hiR ⊢; omega
      · simp only [loc_updLocal, upd, ite_true, id]
        exact hrb

end LHL.Conc.Programs.OnTheFlyGC.FineRG
