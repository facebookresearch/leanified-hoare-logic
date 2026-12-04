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
  The rely-guarantee triple of the mutator, for the coarse-grained
  solution (`CoarseRGDefs.lean`).  Ported from Leanified's
  `CoarseRGMut.lean`.

  ## Assertions

  `I` throughout.  Before `pn := 0` the ghost is `(NIL, left)`
  (`MutPre`), after it also `pn = NIL` (`Init1`); from `ps := 0` on, and
  as the loop invariant, the ghost is the edge the locals name,
  `(pn, ps ≠ 0)` (`Loop`).  Each is stable under `Gc`, which keeps the
  ghost and `Inv`; the locals are the mutator's own.  The `havoc`s write
  locals other than `pn` and `ps`.

  ## The atomic M2

  `Triple.atomic`, the body by a WP derivation (`m2_wp`), with
  `ReachCode.reachCode_wp` for the marking: every run that ends shades
  the last edge's target, then redirects a valid choice, which becomes the
  last edge, or does nothing (`M2Post`), keeping `Base`, `M`, `R` and
  `creach`.  That is `M2Mem` for the ghost `(pn, ps ≠ 0)` after the
  block, whose source is reachable (`Reachable.redirect_src`, or
  `reachable_shade`).
-/
import LHLConc.Programs.OnTheFlyGC.CoarseRGDefs

namespace LHL.Conc.Programs.OnTheFlyGC.CoarseRG

open LHL LHL.Conc LHL.Conc.RG LHL.WP
open Graph (Mem Reachable P2 P3 Edge cellN)

/-! ## Assertions -/

/-- After `pn := 0`. -/
def Init1 : GAssn Gh := fun g σ => I g σ ∧ g = (NIL, false) ∧ σ.loc "pn" = NIL

/-- The mutator's previously redirected edge `(pn, ps)`, left if `ps = 0`. -/
def last (ℓ : Var → Int) : Edge := (ℓ "pn", decide (ℓ "ps" ≠ 0))

/-- The loop invariant: the ghost is the edge the locals `(pn, ps)` name. -/
def Loop : GAssn Gh := fun g σ => I g σ ∧ g = last σ.loc

/-! ## Stability under the collector's guarantee -/

theorem mutPre_stable : Stable Gc MutPre := by
  rintro g σ g' γ' ⟨hI, hg⟩ ⟨rfl, -, -, -, -, hII⟩
  exact ⟨hII hI, hg⟩

theorem init1_stable : Stable Gc Init1 := by
  rintro g σ g' γ' ⟨hI, hg, hpn⟩ ⟨rfl, -, -, -, -, hII⟩
  exact ⟨hII hI, hg, hpn⟩

theorem loop_stable : Stable Gc Loop := by
  rintro g σ g' γ' ⟨hI, hg⟩ ⟨rfl, -, -, -, -, hII⟩
  exact ⟨hII hI, hg⟩

/-! ## The atomic M2 -/

/-- M2.1, `shadePrev`: read the last edge's target into `u`, shade it. -/
theorem shadePrev_wp {F : ProcTable} {Γ : Contracts} {σ : State} (hb : Base σ.glob)
    (hpn : Reachable (Mem.of σ.glob) (σ.loc "pn")) :
    WpD F Γ shadePrev (okOnly fun τ => τ = shadeSt (σ.updLocal "u"
      ((Mem.of σ.glob).tgt (last σ.loc))) ((Mem.of σ.glob).tgt (last σ.loc))) σ := by
  have hwf := hb.wf
  have hn := Graph.Reachable.node hwf hpn
  have hx : (Mem.of σ.glob).node ((Mem.of σ.glob).tgt (last σ.loc)) :=
    (Reachable.step _ hpn).node hwf
  refine WpD.seq_ok (P := fun τ => τ = σ.updLocal "u" ((Mem.of σ.glob).tgt (last σ.loc))) ?_
    fun τ h => ?_
  · by_cases hps : σ.loc "ps" = 0
    · refine .ite_true (by rw [eval_eq rfl rfl]; simp [hps])
        (.lassign (eval_node hb (.inl rfl) rfl hn) ?_)
      show _ = _
      simp [last, Mem.tgt, hps, Mem.of]
    · refine .ite_false (by rw [eval_eq rfl rfl]; simp [hps])
        (.lassign (eval_node hb (.inr (.inl rfl)) rfl hn) ?_)
      show _ = _
      simp [last, Mem.tgt, hps, Mem.of]
  · subst h
    exact shade_wp (by simp [evalExpr, upd]) hx.1 (col_bound hb hx)

/-- The test of M2.2's choice, `mreach` holding the marks of `reachCode`. -/
theorem chosenOk_eval {τ : State} {m : Mem} (hM : (Mem.of τ.glob).M = m.M)
    (hml : (τ.glob.arrs "mreach").length = (τ.glob.vars "M").toNat)
    (hmark : ∀ j, 0 ≤ j → j < τ.glob.vars "M" →
      (Reachable m j → cellN τ.glob "mreach" j = 1) ∧
        (¬ Reachable m j → cellN τ.glob "mreach" j = 0)) :
    ∃ v, evalBExpr chosenOk τ = .ok v ∧ (v = true ↔ (0 ≤ τ.loc "n" ∧ τ.loc "n" < m.M ∧
      0 ≤ τ.loc "t" ∧ τ.loc "t" < m.M ∧ Reachable m (τ.loc "n") ∧ Reachable m (τ.loc "t"))) := by
  simp only [Mem.of_M] at hM
  have hand : ∀ {b₁ b₂ : BExpr} {v₁ v₂ : Bool}, evalBExpr b₁ τ = .ok v₁ →
      (v₁ = true → evalBExpr b₂ τ = .ok v₂) → evalBExpr (b₁ &&? b₂) τ = .ok (v₁ && v₂) := by
    intro b₁ b₂ v₁ v₂ h₁ h₂
    cases v₁
    · rw [LHL.Lib.evalBExpr_and_of_false h₁]; rfl
    · rw [LHL.Lib.evalBExpr_and_of_true h₁, h₂ rfl]; rfl
  have hrd : ∀ y : Var, 0 ≤ τ.loc y → τ.loc y < τ.glob.vars "M" →
      evalBExpr (A "mreach" (V y) ==? 1) τ =
        .ok (decide (cellN τ.glob "mreach" (τ.loc y) = 1)) := fun y h0 h1 =>
    eval_eq (eval_read rfl h0 (by rw [hml]; omega)) rfl
  have e := hand (hand (hand (hand (hand (eval_le (σ := τ) (e₁ := 0) (e₂ := V "n") rfl rfl)
    fun _ => eval_lt (e₁ := V "n") (e₂ := M) rfl rfl) fun _ => eval_le (e₁ := 0) (e₂ := V "t") rfl rfl)
    fun _ => eval_lt (e₁ := V "t") (e₂ := M) rfl rfl)
    fun h => hrd "n" (by simp at h; omega) (by simp at h; omega))
    fun h => hrd "t" (by simp at h; omega) (by simp at h; omega)
  refine ⟨_, e, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨h1, by omega, h3, by omega, ?_, ?_⟩
    · exact Classical.byContradiction fun hr => by
        rw [(hmark _ h1 h2).2 hr] at h5; exact absurd h5 (by decide)
    · exact Classical.byContradiction fun hr => by
        rw [(hmark _ h3 h4).2 hr] at h6; exact absurd h6 (by decide)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, by omega⟩, h3⟩, by omega⟩, (hmark _ h1 (by omega)).1 h5⟩,
      (hmark _ h3 (by omega)).1 h6⟩

/-- M2's effect on the memory and the mutator's last edge, from `g` and
    locals `ℓ` to `g'` and `ℓ'`: the target of the last edge shaded; then,
    if the choice was valid, the chosen edge (the new last edge, from a
    reachable node) redirected towards a reachable node, else nothing
    more. -/
def M2Post (g : Mem) (ℓ : Var → Int) (g' : Mem) (ℓ' : Var → Int) : Prop :=
  (∃ t, Reachable g (ℓ' "pn") ∧ Reachable g t ∧
      g' = (g.shade (g.tgt (last ℓ))).redirect (last ℓ') t) ∨
    (g' = g.shade (g.tgt (last ℓ)) ∧ last ℓ' = last ℓ)

namespace M2Post

variable {g g' : Mem} {ℓ ℓ' : Var → Int}

theorem m2Mem (h : M2Post g ℓ g' ℓ') : M2Mem g (last ℓ) g' (last ℓ') := by
  rcases h with ⟨t, hn, ht, he⟩ | ⟨he, hl⟩
  · exact .inr ⟨last ℓ', t, hn, ht, he, rfl⟩
  · exact .inl ⟨he, hl⟩

theorem reach_pn (h : M2Post g ℓ g' ℓ') (hpn : Reachable g (ℓ "pn")) :
    Reachable g' (ℓ' "pn") := by
  rcases h with ⟨t, hn, -, rfl⟩ | ⟨rfl, he⟩
  · exact Graph.Reachable.redirect_src (e := last ℓ') (Graph.reachable_shade.2 hn)
  · have : ℓ' "pn" = ℓ "pn" := congrArg Prod.fst he
    exact this ▸ Graph.reachable_shade.2 hpn

theorem wf (h : M2Post g ℓ g' ℓ') (hwf : g.WF) : g'.WF := by
  rcases h with ⟨t, -, ht, rfl⟩ | ⟨rfl, -⟩
  · exact Graph.WF.redirect (Graph.WF.shade hwf) (by simpa [Mem.node] using ht.node hwf)
  · exact Graph.WF.shade hwf

theorem colOk (h : M2Post g ℓ g' ℓ') (hc : g.ColOk) : g'.ColOk := by
  rcases h with ⟨t, -, -, rfl⟩ | ⟨rfl, -⟩
  · exact Graph.ColOk.redirect (Graph.ColOk.shade hc _) _ _
  · exact Graph.ColOk.shade hc _

end M2Post

/-- M2.2's test and redirect, after `reachCode "mreach"`: a valid choice
    is redirected and remembered as the last edge; an invalid one changes
    nothing. -/
theorem redirectIf_wp {F : ProcTable} {Γ : Contracts} {τ : State} {m : Mem} (hb : Base τ.glob)
    (hM : (Mem.of τ.glob).M = m.M)
    (hmark : ∀ j, 0 ≤ j → j < τ.glob.vars "M" →
      (Reachable m j → cellN τ.glob "mreach" j = 1) ∧
        (¬ Reachable m j → cellN τ.glob "mreach" j = 0)) :
    WpD F Γ (WHEN chosenOk redirect) (okOnly fun τ' =>
      τ'.glob.vars = τ.glob.vars ∧ (∀ a, (τ'.glob.arrs a).length = (τ.glob.arrs a).length) ∧
      τ'.glob.arrs "creach" = τ.glob.arrs "creach" ∧
      (∀ y : Var, y ≠ "pn" → y ≠ "ps" → τ'.loc y = τ.loc y) ∧
      ((Reachable m (τ.loc "n") ∧ Reachable m (τ.loc "t") ∧
          Mem.of τ'.glob = (Mem.of τ.glob).redirect (τ.loc "n", decide (τ.loc "s" ≠ 0))
            (τ.loc "t") ∧
          τ'.loc "pn" = τ.loc "n" ∧ τ'.loc "ps" = τ.loc "s") ∨ τ' = τ)) τ := by
  obtain ⟨v, hv, hiff⟩ := chosenOk_eval hM hb.lenMreach hmark
  cases v
  · exact .ite_false hv (.skip ⟨rfl, fun _ => rfl, rfl, fun _ _ _ => rfl, .inr rfl⟩)
  obtain ⟨h1, h2, -, -, r1, r2⟩ := hiff.1 rfl
  simp only [Mem.of_M] at hM
  refine .ite_true hv (WpD.seq_ok (P := fun τ₁ => τ₁.loc = τ.loc ∧
      Mem.of τ₁.glob = (Mem.of τ.glob).redirect (τ.loc "n", decide (τ.loc "s" ≠ 0)) (τ.loc "t") ∧
      τ₁.glob.vars = τ.glob.vars ∧ (∀ a, (τ₁.glob.arrs a).length = (τ.glob.arrs a).length) ∧
      τ₁.glob.arrs "creach" = τ.glob.arrs "creach") ?_ fun τ₁ ⟨hl, hm, hv, hlen, hc⟩ => ?_)
  · by_cases hs : τ.loc "s" = 0
    · refine .ite_true (by rw [eval_eq rfl rfl]; simp [hs])
        (.store rfl rfl h1 (by rw [hb.lenLeft]; omega) ⟨rfl, ?_, rfl, fun _ => length_updArr_set, ?_⟩)
      · rw [Graph.of_store_left h1 (by rw [hb.lenLeft]; omega)]; simp [hs]
      · exact arrs_updArr_ne (by decide)
    · refine .ite_false (by rw [eval_eq rfl rfl]; simp [hs])
        (.store rfl rfl h1 (by rw [hb.lenRight]; omega) ⟨rfl, ?_, rfl, fun _ => length_updArr_set, ?_⟩)
      · rw [Graph.of_store_right h1 (by rw [hb.lenRight]; omega)]; simp [hs]
      · exact arrs_updArr_ne (by decide)
  · refine WpD.seq_ok (.lassign rfl rfl) fun τ₂ h₂ => ?_
    subst h₂
    refine .lassign rfl ⟨hv, hlen, hc, fun y hy1 hy2 => ?_, .inl ⟨r1, r2, hm, ?_, ?_⟩⟩
    · simp [upd, hy1, hy2, hl]
    · simp [upd, hl]
    · simp [upd, hl]

/-- The atomic M2 from the mutator's view: every run that ends leaves
    `Base`, `M`, `R` and `creach` unchanged, and the memory changed as
    `M2Post` says. -/
theorem m2_wp {F : ProcTable} {Γ : Contracts} {σ : State} (hb : Base σ.glob)
    (hpn : Reachable (Mem.of σ.glob) (σ.loc "pn")) :
    WpD F Γ (shadePrev ;; redirectIfOk)
      (okOnly fun τ => Base τ.glob ∧ τ.glob.arrs "creach" = σ.glob.arrs "creach" ∧
        τ.glob.vars = σ.glob.vars ∧ M2Post (Mem.of σ.glob) σ.loc (Mem.of τ.glob) τ.loc) σ := by
  refine WpD.seq_ok (shadePrev_wp hb hpn) fun σ₁ h₁ => ?_
  subst h₁
  have hx : (Mem.of σ.glob).node ((Mem.of σ.glob).tgt (last σ.loc)) :=
    (Reachable.step _ hpn).node hb.wf
  generalize hxd : (Mem.of σ.glob).tgt (last σ.loc) = x at hx
  have hxl : x.toNat < ((σ.updLocal "u" x).glob.arrs "col").length := col_bound hb hx
  have hm₁ : Mem.of (shadeSt (σ.updLocal "u" x) x).glob = (Mem.of σ.glob).shade x :=
    of_shadeSt hx.1 hxl
  have hb₁ : Base (shadeSt (σ.updLocal "u" x) x).glob := base_shadeSt hb hx.1 hxl
  have hl₁ : (shadeSt (σ.updLocal "u" x) x).loc = upd σ.loc "u" x := by simp
  have hv₁ : (shadeSt (σ.updLocal "u" x) x).glob.vars = σ.glob.vars := shadeSt_vars
  have hc₁ : (shadeSt (σ.updLocal "u" x) x).glob.arrs "creach" = σ.glob.arrs "creach" :=
    shadeSt_arrs (by decide)
  generalize shadeSt (σ.updLocal "u" x) x = σ₁ at hm₁ hb₁ hl₁ hv₁ hc₁ ⊢
  unfold redirectIfOk
  refine WpD.seq_ok (ReachCode.reachCode_wp (by decide) (by decide) hb₁.wf
    ⟨hb₁.lenLeft, hb₁.lenRight, hb₁.lenMreach⟩) fun τ ⟨hτ, hloc⟩ => ?_
  have hmτ : Mem.of τ.glob = Mem.of σ₁.glob := by
    rw [hτ]; exact Graph.of_store_other (by decide) (by decide) (by decide)
  have hvτ : τ.glob.vars = σ.glob.vars := by rw [hτ, ← hv₁]; rfl
  have hcτ : τ.glob.arrs "creach" = σ.glob.arrs "creach" := by
    rw [hτ, ← hc₁]; simp [ReachCode.reachGlob, upd]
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
  refine (redirectIf_wp hbτ (by rw [hmτ]) hmark).okOnly_mono ?_
  rintro τ' ⟨hv', hl', hc', hloc', hcase⟩
  have hlocτ : ∀ y : Var, y ≠ "u" → y ≠ "rj" → y ≠ "rr" → τ.loc y = σ.loc y := by
    intro y h1 h2 h3; rw [hloc y h2 h3, hl₁]; simp [upd, h1]
  have hpost : M2Post (Mem.of σ.glob) σ.loc (Mem.of τ'.glob) τ'.loc := by
    rw [hmτ, hm₁, ← hxd] at hcase
    rcases hcase with ⟨r1, r2, hm, hpn', hps'⟩ | rfl
    · refine .inl ⟨τ.loc "t", ?_, Graph.reachable_shade.1 r2, ?_⟩
      · rw [hpn']; exact Graph.reachable_shade.1 r1
      · rw [hm]; simp only [last, hpn', hps']
    · refine .inr ⟨by rw [hmτ, hm₁, hxd], ?_⟩
      simp only [last, hlocτ "pn" (by decide) (by decide) (by decide),
        hlocτ "ps" (by decide) (by decide) (by decide)]
  refine ⟨hbτ.of (hpost.wf hb.wf) (hpost.colOk hb.colOk) (by rw [hv']) hl', by rw [hc', hcτ],
    by rw [hv', hvτ], hpost⟩

theorem m2_post {F : ProcTable} {g : Gh} {σ : State} (h : Loop g σ) :
    AtomicPost F Gm (shadePrev ;; redirectIfOk) Loop (fun _ => Never) g σ := by
  obtain ⟨hI, rfl⟩ := h
  refine atomicPost_of_wp (m2_wp hI.1 hI.2) fun τ ⟨hB, hcr, hv, hpost⟩ => ?_
  have hI' : I (last τ.loc) τ := ⟨hB, hpost.reach_pn hI.2⟩
  exact ⟨last τ.loc, Guar.of_gu ⟨hpost.m2Mem, hcr, by rw [hv], by rw [hv], fun _ => hI'⟩, hI', rfl⟩

/-! ## The mutator -/

theorem mutator_rg {F : ProcTable} {Γ : RGTable Gh} :
    Triple F Γ Gc Gm MutPre mutatorCoarse Never (fun _ => Never) := by
  refine Triple.seq (M := Loop) ?_ ?_
  · refine Triple.seq (M := Init1) ?_ ?_
    · refine Triple.lassign mutPre_stable fun g σ ⟨hI, hg⟩ => ⟨NIL, rfl, g, .updLocal, ?_⟩
      exact ⟨hI, hg, by simp [upd]⟩
    · refine Triple.lassign init1_stable fun g σ ⟨hI, hg, hpn⟩ => ⟨0, rfl, g, .updLocal, ?_⟩
      refine ⟨hI, ?_⟩
      simp [hg, last, upd, hpn]
  · refine Triple.whileDo (P₁ := Loop) loop_stable (fun g σ hp => ⟨true, rfl, fun _ => hp, nofun⟩) ?_
    refine Triple.seq (M := Loop) ?_ ?_
    · have hv : ∀ x : Var, x ≠ "pn" → x ≠ "ps" →
          Triple F Γ Gc Gm Loop (.basic (.havocL x)) Loop (fun _ => Never) := by
        intro x hpn hps
        refine Triple.havocL loop_stable fun g σ ⟨hI, hg⟩ v => ⟨g, .updLocal, hI, ?_⟩
        simp [hg, last, upd, Ne.symm hpn, Ne.symm hps]
      exact Triple.seq (hv "n" (by decide) (by decide))
        (Triple.seq (hv "s" (by decide) (by decide)) (hv "t" (by decide) (by decide)))
    · exact Triple.atomic loop_stable (fun _ _ => Stable.const _) fun g σ h => m2_post h

end LHL.Conc.Programs.OnTheFlyGC.CoarseRG
