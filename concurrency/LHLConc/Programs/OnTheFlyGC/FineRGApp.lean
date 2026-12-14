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
  The rely-guarantee triple of the collector's appending phase, for the
  fine-grained solution (`FineRGDefs.lean`).  The program and the
  assertions are those of `CoarseRGApp.lean`; only the rely (the mutator's
  guarantee `Gm`, `MutAct`) differs.  Ported from Leanified's
  `FineRGApp.lean`.

  ## Assertions

  Each is `I` and a fact about the memory and the collector's locals `i`,
  `c`, after Leanified's `CoarseInv.lean`:

  - at entry (`Marked`): no node grey, no white node reachable;
  - the loop invariant (`InvP`): `AppInv` at `i`, `0 ≤ i ≤ M`; the body's
    precondition (`BodyP`): `i < M` too;
  - after `c := col[i]` (`ReadP`): `c` white and node `i` white and
    garbage, or `c` black and node `i` black; in the white branch
    (`WhiteP`): node `i` white and garbage; in the other (`BlackP`): node
    `i` black (`c` grey is impossible, so `fail` is unreachable);
  - after the append or the whitening (`NextP`): `AppInv` at `i + 1`.

  ## Stability

  A mutator step (`Gm`) is an M2.1, which shades the target of the last
  edge, reachable by `Inv`, so a node that is not white, or is garbage,
  keeps its colour, and no node becomes reachable; or an M2.2, which
  recolours nothing and, redirecting towards a reachable node, makes no
  node reachable (`m2_facts`).  So every assertion is
  stable (`stable_of`, with `appInv_m2`).

  ## The collector's steps

  The atomic append ends in the three stores, as `reachCode` marks node
  `i` garbage (`appendChecked_wp`); appending a garbage node makes only
  it reachable (`reachable_append`), so `Gc` holds.  Whitening is a store
  of a colour, `Gc` likewise.
-/
import LHLConc.Programs.OnTheFlyGC.FineRGDefs

namespace LHL.Conc.Programs.OnTheFlyGC.FineRG

open LHL LHL.Conc LHL.Conc.RG LHL.WP
open Graph (Mem Reachable Edge cellN)

/-! ## An M2 step on the memory -/

/-- A mutator step colours as shading the last edge's target (M2.1) or not
    at all (M2.2), keeps `M`, and makes no node reachable. -/
theorem m2_facts {m m' : Mem} {g g' : Gh} (h : MutAct m g m' g') :
    (m'.col = (m.shade (m.tgt g.1)).col ∨ m'.col = m.col) ∧ m'.M = m.M ∧
      ∀ x, Reachable m' x → Reachable m x := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, e, t, -, ht, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact ⟨.inl rfl, Graph.Mem.M_shade, fun _ hx => Graph.reachable_shade.1 hx⟩
  · exact ⟨.inr Graph.Mem.col_redirect, Graph.Mem.M_redirect,
      fun _ hx => Graph.Reachable.of_redirect ht hx⟩
  · exact ⟨.inr rfl, rfl, fun _ hx => hx⟩

/-- A mutator step keeps the colour of a node that is not white, or is
    garbage: the shaded target is reachable. -/
theorem m2_col_eq {m m' : Mem} {g g' : Gh} (hl : Reachable m g.1.1)
    (h : MutAct m g m' g') {x : Int} (hx : m.col x = white → ¬ Reachable m x) :
    m'.col x = m.col x := by
  rcases (m2_facts h).1 with h1 | h1
  · rw [h1, Graph.Mem.col_shade]
    split
    · rename_i hc
      obtain ⟨rfl, hw⟩ := hc
      obtain ⟨⟨n, s⟩, b⟩ := g
      exact absurd (Graph.Reachable.step s hl) (hx hw)
    · rfl
  · rw [h1]

theorem m2_node {m m' : Mem} {g g' : Gh} (h : MutAct m g m' g') {x : Int}
    (hx : m'.node x) : m.node x := by
  simpa [Graph.Mem.node, (m2_facts h).2.1] using hx

theorem m2_black {m m' : Mem} {g g' : Gh} (h : MutAct m g m' g') {x : Int}
    (hx : m'.col x = black) : m.col x = black := by
  rcases (m2_facts h).1 with h1 | h1 <;> rw [h1] at hx
  · exact Graph.Mem.black_of_shade hx
  · exact hx

theorem appInv_m2 {m m' : Mem} {g g' : Gh} (hl : Reachable m g.1.1)
    (h : MutAct m g m' g') {i : Int} (ha : AppInv m i) : AppInv m' i := by
  refine ⟨fun j hj hlt hb => ha.1 j (m2_node h hj) hlt (m2_black h hb), fun j hj hle => ?_⟩
  obtain ⟨hg, hw⟩ := ha.2 j (m2_node h hj) hle
  rw [m2_col_eq hl h hw]
  exact ⟨hg, fun hwh hr => hw hwh ((m2_facts h).2.2 j hr)⟩

/-- M2 keeps a white garbage node white and garbage. -/
theorem m2_garbage {m m' : Mem} {g g' : Gh} (hl : Reachable m g.1.1)
    (h : MutAct m g m' g') {x : Int} (hw : m.col x = white) (hg : ¬ Reachable m x) :
    m'.col x = white ∧ ¬ Reachable m' x :=
  ⟨by rw [m2_col_eq hl h (fun _ => hg)]; exact hw, fun hr => hg ((m2_facts h).2.2 x hr)⟩

/-- M2 keeps a black node black. -/
theorem m2_black_eq {m m' : Mem} {g g' : Gh} (hl : Reachable m g.1.1)
    (h : MutAct m g m' g') {x : Int} (hb : m.col x = black) : m'.col x = black := by
  rw [m2_col_eq hl h (fun hw => absurd (hb.symm.trans hw) (by decide))]
  exact hb

/-! ## Assertions -/

/-- `I`, and a fact about the ghost, the memory and the locals `i`, `c`. -/
def AA (P : Gh → Mem → Int → Int → Prop) : GAssn Gh :=
  fun g σ => I g σ ∧ P g (Mem.of σ.glob) (σ.loc "i") (σ.loc "c")

/-- Stable under `Gm` when an M2 step from a memory where the last edge's
    source is reachable keeps the fact. -/
theorem stable_of {P : Gh → Mem → Int → Int → Prop}
    (h : ∀ g g' m m' i c, Reachable m g.1.1 → MutAct m g m' g' → P g m i c → P g' m' i c) :
    Stable Gm (AA P) := by
  rintro g σ g' γ' ⟨hI, hP⟩ ⟨hm, -, -, -, hII⟩
  exact ⟨hII hI, h _ _ _ _ _ _ hI.2 hm hP⟩

/-- The loop invariant. -/
def InvP : Gh → Mem → Int → Int → Prop := fun _ m i _ => AppInv m i ∧ 0 ≤ i ∧ i ≤ m.M

/-- The loop body's precondition. -/
def BodyP : Gh → Mem → Int → Int → Prop := fun _ m i _ => AppInv m i ∧ 0 ≤ i ∧ i < m.M

/-- After `c := col[i]`. -/
def ReadP : Gh → Mem → Int → Int → Prop := fun _ m i c =>
  AppInv m i ∧ 0 ≤ i ∧ i < m.M ∧
    (c = white ∧ m.col i = white ∧ ¬ Reachable m i ∨ c = black ∧ m.col i = black)

/-- Before the atomic append. -/
def WhiteP : Gh → Mem → Int → Int → Prop := fun _ m i _ =>
  AppInv m i ∧ 0 ≤ i ∧ i < m.M ∧ m.col i = white ∧ ¬ Reachable m i

/-- In the other branch, and before whitening. -/
def BlackP : Gh → Mem → Int → Int → Prop := fun _ m i c =>
  AppInv m i ∧ 0 ≤ i ∧ i < m.M ∧ c = black ∧ m.col i = black

/-- After the append or the whitening. -/
def NextP : Gh → Mem → Int → Int → Prop := fun _ m i _ =>
  AppInv m (i + 1) ∧ 0 ≤ i ∧ i < m.M

theorem stable_marked : Stable Gm Marked := by
  rintro g σ g' γ' ⟨hI, hng, hnw⟩ ⟨hm, -, -, -, hII⟩
  have hx : ∀ x, (Mem.of σ.glob).col x = white → ¬ Reachable (Mem.of σ.glob) x :=
    fun x hw hr => hnw x hr hw
  refine ⟨hII hI, fun j => ?_, fun j hr => ?_⟩
  · rw [m2_col_eq hI.2 hm (hx j)]; exact hng j
  · rw [m2_col_eq hI.2 hm (hx j)]; exact hnw j ((m2_facts hm).2.2 j hr)

theorem stable_inv : Stable Gm (AA InvP) := stable_of fun g g' m m' i c hl hm hp =>
  ⟨appInv_m2 hl hm hp.1, hp.2.1, by rw [(m2_facts hm).2.1]; exact hp.2.2⟩

theorem stable_body : Stable Gm (AA BodyP) := stable_of fun g g' m m' i c hl hm hp =>
  ⟨appInv_m2 hl hm hp.1, hp.2.1, by rw [(m2_facts hm).2.1]; exact hp.2.2⟩

theorem stable_next : Stable Gm (AA NextP) := stable_of fun g g' m m' i c hl hm hp =>
  ⟨appInv_m2 hl hm hp.1, hp.2.1, by rw [(m2_facts hm).2.1]; exact hp.2.2⟩

theorem stable_read : Stable Gm (AA ReadP) := stable_of fun g g' m m' i c hl hm hp => by
  obtain ⟨ha, h0, hM, hr⟩ := hp
  refine ⟨appInv_m2 hl hm ha, h0, by rw [(m2_facts hm).2.1]; exact hM, ?_⟩
  rcases hr with ⟨hc, hw, hg⟩ | ⟨hc, hb⟩
  · exact .inl ⟨hc, m2_garbage hl hm hw hg⟩
  · exact .inr ⟨hc, m2_black_eq hl hm hb⟩

theorem stable_white : Stable Gm (AA WhiteP) := stable_of fun g g' m m' i c hl hm hp => by
  obtain ⟨ha, h0, hM, hw, hg⟩ := hp
  exact ⟨appInv_m2 hl hm ha, h0, by rw [(m2_facts hm).2.1]; exact hM, m2_garbage hl hm hw hg⟩

theorem stable_black : Stable Gm (AA BlackP) := stable_of fun g g' m m' i c hl hm hp => by
  obtain ⟨ha, h0, hM, hc, hb⟩ := hp
  exact ⟨appInv_m2 hl hm ha, h0, by rw [(m2_facts hm).2.1]; exact hM, hc, m2_black_eq hl hm hb⟩

/-! ## The derivation -/

section Steps

variable {F : ProcTable} {Γ : RGTable Gh}

/-- `i := 0`, from `Marked`. -/
theorem init_rg : Triple F Γ Gm Gc Marked (CMD ("i" ::= 0)) (AA InvP) (fun _ => Never) := by
  refine Triple.lassign stable_marked fun g σ ⟨hI, hng, hnw⟩ => ⟨0, rfl, g, .updLocal, hI, ?_⟩
  have := hI.1.two_le_M
  refine ⟨?_, ?_, ?_⟩ <;> simp only [glob_updLocal, loc_updLocal, upd, ite_true]
  · exact AppInv.start hng hnw
  · decide
  · simp only [Mem.of_M]; omega

/-- `c := col[i]`: node `i` is white and garbage, or black. -/
theorem read_rg :
    Triple F Γ Gm Gc (AA BodyP) (CMD ("c" ::= A "col" (V "i"))) (AA ReadP) (fun _ => Never) := by
  refine Triple.lassign stable_body fun g σ ⟨hI, ha, h0, hM⟩ => ?_
  refine ⟨_, eval_node hI.1 (.inr (.inr rfl)) rfl ⟨h0, hM⟩, g, .updLocal, hI, ?_⟩
  have ei : upd σ.loc "c" (cellN σ.glob "col" (σ.loc "i")) "i" = σ.loc "i" := by simp [upd]
  have ec : upd σ.loc "c" (cellN σ.glob "col" (σ.loc "i")) "c" = cellN σ.glob "col" (σ.loc "i") := by
    simp [upd]
  show ReadP g (Mem.of σ.glob) (upd σ.loc "c" (cellN σ.glob "col" (σ.loc "i")) "i")
    (upd σ.loc "c" (cellN σ.glob "col" (σ.loc "i")) "c")
  rw [ei, ec]
  refine ⟨ha, h0, hM, ?_⟩
  rcases AppInv.read ha hI.1.colOk ⟨h0, hM⟩ with ⟨hw, hg⟩ | hb
  · exact .inl ⟨hw, hw, hg⟩
  · exact .inr ⟨hb, hb⟩

/-- `i := i + 1`. -/
theorem incr_rg :
    Triple F Γ Gm Gc (AA NextP) (CMD ("i" ::= V "i" + 1)) (AA InvP) (fun _ => Never) := by
  refine Triple.lassign stable_next fun g σ ⟨hI, ha, h0, hM⟩ =>
    ⟨σ.loc "i" + 1, rfl, g, .updLocal, hI, ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp only [glob_updLocal, loc_updLocal, upd, ite_true]
  · exact ha
  · omega
  · omega

/-- The atomic append of a white garbage node: `Gc`, as only that node
    becomes reachable. -/
theorem append_rg :
    Triple F Γ Gm Gc (AA WhiteP) (ATOMIC appendChecked) (AA NextP) (fun _ => Never) := by
  refine Triple.atomic stable_white (fun _ _ => Stable.const _) fun g σ hp => ?_
  obtain ⟨hI, ha, h0, hM, hw, hg⟩ := hp
  have hn : (Mem.of σ.glob).node (σ.loc "i") := ⟨h0, hM⟩
  refine atomicPost_of_wp (appendChecked_wp hI.1 h0 hM hg) fun τ ⟨hb', heq, hv, hmr, hloc⟩ => ?_
  have hreach : ∀ x, Reachable (Mem.of σ.glob) x → Reachable (Mem.of τ.glob) x := fun x hx => by
    rw [heq]; exact (Graph.reachable_append hI.1.wf hn hg).2 (.inl hx)
  have hI' : I g τ := ⟨hb', hreach _ hI.2⟩
  refine ⟨g, .of_gu (Gc.intro hb' hreach hmr (by rw [hv]) (by rw [hv])), hI', ?_⟩
  show NextP g (Mem.of τ.glob) (τ.loc "i") (τ.loc "c")
  rw [heq, hloc "i" (by decide) (by decide)]
  exact ⟨AppInv.append hI.1.wf ha hn hw hg, h0, by simpa [Graph.Mem.append] using hM⟩

/-- Whitening a black node: `Gc`, as colours do not change reachability. -/
theorem whiten_rg :
    Triple F Γ Gm Gc (AA BlackP) (CMD ("col"⟦V "i"⟧ ::= .lit white)) (AA NextP)
      (fun _ => Never) := by
  refine Triple.store stable_black fun g σ hp => ?_
  obtain ⟨hI, ha, h0, hM, -, -⟩ := hp
  have hM' : σ.loc "i" < σ.glob.vars "M" := hM
  obtain ⟨hb', heq⟩ := base_store_col (σ := σ) (v := white) hI.1 h0 hM' (.inl rfl)
  have hreach : ∀ x, Reachable (Mem.of σ.glob) x →
      Reachable (Mem.of (σ.updArr "col" ((σ.glob.arrs "col").set (σ.loc "i").toNat white)).glob) x :=
    fun x hx => by rw [heq]; exact Graph.reachable_setCol.2 hx
  refine ⟨σ.loc "i", white, rfl, rfl, h0, col_bound hI.1 ⟨h0, hM⟩, g,
    .of_gu (Gc.intro hb' hreach (arrs_updArr_ne (by decide)) rfl rfl), ⟨hb', hreach _ hI.2⟩, ?_⟩
  show NextP g _ (σ.loc "i") (σ.loc "c")
  rw [heq]
  exact ⟨AppInv.whiten ha, h0, by simpa using hM⟩

end Steps

theorem app_rg {F : ProcTable} {Γ : RGTable Gh} :
    Triple F Γ Gm Gc Marked appending ColPre (fun _ => Never) := by
  refine Triple.seq init_rg (Triple.whileDo (P₁ := AA BodyP) stable_inv (fun g σ hp => ?_) ?_)
  · obtain ⟨hI, ha, h0, hM⟩ := hp
    refine ⟨_, eval_lt rfl rfl, fun hv => ⟨hI, ha, h0, by simpa using hv⟩,
      fun hv => ⟨hI, AppInv.noBlack ha ?_⟩⟩
    simp at hv; simpa using hv
  refine Triple.seq read_rg (Triple.seq ?_ incr_rg)
  refine Triple.ite (P₁ := AA WhiteP) (P₂ := AA BlackP) stable_read (fun g σ hp => ?_) append_rg ?_
  · obtain ⟨hI, ha, h0, hM, hr⟩ := hp
    refine ⟨_, eval_eq rfl rfl, fun hv => ?_, fun hv => ?_⟩
    · have hv := of_decide_eq_true hv
      rcases hr with ⟨-, hw, hg⟩ | ⟨hc, -⟩
      · exact ⟨hI, ha, h0, hM, hw, hg⟩
      · rw [hc] at hv; cases hv
    · have hv := of_decide_eq_false hv
      rcases hr with ⟨hc, -⟩ | ⟨hc, hb⟩
      · exact absurd hc hv
      · exact ⟨hI, ha, h0, hM, hc, hb⟩
  · refine Triple.ite (P₁ := AA BlackP) (P₂ := fun _ _ => False) stable_black
      (fun g σ hp => ⟨_, eval_eq rfl rfl, fun _ => hp, fun hv => ?_⟩) whiten_rg Triple.false_pre
    exact absurd hp.2.2.2.2.1 (of_decide_eq_false hv)

end LHL.Conc.Programs.OnTheFlyGC.FineRG
