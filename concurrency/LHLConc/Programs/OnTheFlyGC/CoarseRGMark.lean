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
  The rely-guarantee triple of the collector's marking phase
  (`i := 0; k := M` and the marking cycle), for the coarse-grained
  solution (`CoarseRGDefs.lean`).  Ported from Leanified's
  `CoarseRGMark.lean`.

  The assertions are `I` and a fact of the ghost, the memory and the
  collector's locals (`Asn`), after Leanified's `CoarseInv.lean`, with `P3`
  read from the ghost: the loop invariant is `Mk` (every root shaded, P2,
  P3 for the ghost edge, `i` and `k` in range) with the scan's argument
  `Scan m i k`.

  Each is stable under the mutator's guarantee by one lemma
  (`Asn.stable`): an M2 step shades a reachable node and makes no node
  reachable (`Trans`), and keeps P2 and P3 with the ghost updated
  (`m2_P2_P3`).  The collector's steps: four assignments to locals, and
  the atomic C1 (`c1_wp`), which keeps the ghost and reachability.
-/
import LHLConc.Programs.OnTheFlyGC.CoarseRGDefs

namespace LHL.Conc.Programs.OnTheFlyGC.CoarseRG

open LHL LHL.Conc LHL.Conc.RG LHL.WP
open Graph (Mem Reachable P1 P2 P3 Edge cellN)

/-! ## M2 on the memory -/

/-- `g` becomes `g'` with the reachable node `x` shaded and no node made
    reachable. -/
structure Trans (g g' : Mem) (x : Int) : Prop where
  M : g'.M = g.M
  R : g'.R = g.R
  col : ∀ j, g'.col j = (g.shade x).col j
  reach : ∀ {y}, Reachable g' y → Reachable g y
  hx : Reachable g x

namespace Trans

variable {g g' : Mem} {x : Int}

theorem col_of_ne_white (t : Trans g g' x) {j : Int} (h : g.col j ≠ white) :
    g'.col j = g.col j := by
  rw [t.col]; exact Graph.Mem.col_shade_of_ne_white h

theorem white_of (t : Trans g g' x) {j : Int} (h : g'.col j = white) : g.col j = white :=
  Graph.Mem.white_of_shade (t.col j ▸ h)

theorem black_of (t : Trans g g' x) {j : Int} (h : g'.col j = black) : g.col j = black :=
  Graph.Mem.black_of_shade (t.col j ▸ h)

theorem grey (t : Trans g g' x) {j : Int} (h : g.col j = grey) : g'.col j = grey := by
  rw [t.col_of_ne_white (by rw [h]; decide), h]

theorem noBlack (t : Trans g g' x) (h : NoBlack g) : NoBlack g' :=
  fun j hj hb => h j (by simpa [Mem.node, t.M] using hj) (t.black_of hb)

theorem rootsShaded (t : Trans g g' x) (h : g.RootsShaded) : g'.RootsShaded :=
  fun j hj hw => h j (by simpa [Mem.root, t.R] using hj) (t.white_of hw)

/-- In the marking phase's target state the shaded node is already grey
    or black: no colour changes, and nothing becomes reachable. -/
theorem target (t : Trans g g' x) (h : g.NoGrey ∧ g.NoWhiteReach) :
    g'.NoGrey ∧ g'.NoWhiteReach := by
  have hx := h.2 x t.hx
  have hc : ∀ j, g'.col j = g.col j := fun j => by
    rw [t.col, Graph.Mem.col_shade, ite_eq_right (fun h' => hx h'.2)]
  exact ⟨fun j hg => h.1 j (by rwa [← hc]), fun j hj hw => h.2 j (t.reach hj) (by rwa [← hc])⟩

theorem seen (t : Trans g g' x) {i k y : Int} : Seen g' i k y ↔ Seen g i k y := by
  simp only [Seen, t.M]

theorem scan (t : Trans g g' x) {i k : Int} (h : Scan g i k) : Scan g' i k := by
  rcases h with h | ⟨y, hy, hg⟩
  · exact .inl (t.target h)
  · exact .inr ⟨y, fun h => hy (t.seen.1 h), t.grey hg⟩

theorem scan' (t : Trans g g' x) {i k : Int} (h : Scan' g i k) : Scan' g' i k := by
  rcases h with h | ⟨y, hy, hyi, hg⟩
  · exact .inl (t.target h)
  · exact .inr ⟨y, fun h => hy (t.seen.1 h), hyi, t.grey hg⟩

end Trans

/-- An M2 step from a memory whose last edge's source is reachable shades
    the last edge's target and makes no node reachable. -/
theorem m2_trans {m m' : Mem} {last last' : Edge} (hpn : Reachable m last.1)
    (h : M2Mem m last m' last') : Trans m m' (m.tgt last) := by
  have hx : Reachable m (m.tgt last) := Reachable.step last.2 hpn
  rcases h with ⟨rfl, -⟩ | ⟨e, t, -, ht, rfl, -⟩
  · exact ⟨Graph.Mem.M_shade, Graph.Mem.R_shade, fun _ => rfl,
      fun hy => Graph.reachable_shade.1 hy, hx⟩
  · refine ⟨by simp, by simp, fun j => by rw [Graph.Mem.col_redirect], fun hy => ?_, hx⟩
    exact Graph.reachable_shade.1 (Graph.Reachable.of_redirect (Graph.reachable_shade.2 ht) hy)

/-- An M2 step keeps P2, and P3 for the ghost edge, updated. -/
theorem m2_P2_P3 {m m' : Mem} {last last' : Edge} (hwf : m.WF) (hc : m.ColOk)
    (hr : m.RootsShaded) (h2 : P2 m) (h3 : P3 m last) (h : M2Mem m last m' last') :
    P2 m' ∧ P3 m' last' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨e, t, hn, ht, rfl, rfl⟩
  · exact ⟨h2.shade _, h3.shade _⟩
  · exact Graph.P2_P3.M2 hwf hc hr h2 h3 hn ht

/-! ## Assertions and their stability -/

/-- `I`, and a fact `Ψ` of the ghost, the memory and the collector's
    locals. -/
def Asn (Ψ : Edge → Mem → (Var → Int) → Prop) : GAssn Gh :=
  fun g σ => I g σ ∧ Ψ g (Mem.of σ.glob) σ.loc

/-- `Ψ` survives an M2 step from a memory where `Inv` holds. -/
def M2Stable (Ψ : Edge → Mem → (Var → Int) → Prop) : Prop :=
  ∀ g m g' m' ℓ, m.WF → m.ColOk → Reachable m g.1 → M2Mem m g m' g' → Ψ g m ℓ → Ψ g' m' ℓ

theorem Asn.stable {Ψ : Edge → Mem → (Var → Int) → Prop} (h : M2Stable Ψ) : Stable Gm (Asn Ψ) := by
  rintro g σ g' γ' ⟨hI, hΨ⟩ ⟨hm2, -, -, -, hII⟩
  exact ⟨hII hI, h g _ g' _ _ hI.1.wf hI.1.colOk hI.2 hm2 hΨ⟩

/-- An assignment to a collector's local, from `Asn Ψ` to `Asn Ψ'`. -/
theorem assign_local {F : ProcTable} {Γ : RGTable Gh} {Ψ Ψ' : Edge → Mem → (Var → Int) → Prop}
    {x : Var} {e : Expr} (hs : M2Stable Ψ)
    (h : ∀ g σ, I g σ → Ψ g (Mem.of σ.glob) σ.loc →
      ∃ v, evalExpr e σ = .ok v ∧ Ψ' g (Mem.of σ.glob) (upd σ.loc x v)) :
    Triple F Γ Gm Gc (Asn Ψ) (.basic (.lassign x e)) (Asn Ψ') (fun _ => Never) :=
  Triple.lassign (Asn.stable hs) fun g σ ⟨hI, hΨ⟩ => by
    obtain ⟨v, he, h'⟩ := h g σ hI hΨ
    exact ⟨v, he, g, .updLocal, hI, h'⟩

/-- The marking cycle's invariant at node `i` with counter `k`, `P3` for
    the ghost edge `g`. -/
def Mk (g : Edge) (m : Mem) (i k : Int) : Prop :=
  m.RootsShaded ∧ P2 m ∧ P3 m g ∧ 0 ≤ i ∧ i < m.M ∧ 0 ≤ k ∧ k ≤ m.M

theorem Mk.m2 {g g' : Edge} {m m' : Mem} {i k : Int} (hwf : m.WF) (hc : m.ColOk)
    (hpn : Reachable m g.1) (h : M2Mem m g m' g') (hk : Mk g m i k) : Mk g' m' i k := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  have t := m2_trans hpn h
  obtain ⟨a, b⟩ := m2_P2_P3 hwf hc h1 h2 h3 h
  exact ⟨t.rootsShaded h1, a, b, by rw [t.M]; exact h4⟩

/-- Before `i := 0`. -/
def Ψsh : Edge → Mem → (Var → Int) → Prop := fun _ m _ => NoBlack m ∧ m.RootsShaded

/-- After `i := 0`. -/
def Ψi : Edge → Mem → (Var → Int) → Prop := fun _ m ℓ => (NoBlack m ∧ m.RootsShaded) ∧ ℓ "i" = 0

/-- The loop invariant. -/
def Ψinv : Edge → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") ∧ Scan m (ℓ "i") (ℓ "k")

/-- The loop body's precondition. -/
def Ψbody : Edge → Mem → (Var → Int) → Prop := fun g m ℓ => Ψinv g m ℓ ∧ 0 < ℓ "k"

/-- After `c := col[i]`. -/
def Ψread : Edge → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") ∧ 0 < ℓ "k" ∧ (ℓ "c" = grey → m.col (ℓ "i") = grey) ∧
    (ℓ "c" ≠ grey → Scan' m (ℓ "i") (ℓ "k"))

/-- The grey branch. -/
def Ψgrey : Edge → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") ∧ m.col (ℓ "i") = grey

/-- Before C1. -/
def Ψc1 : Edge → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") ∧ m.col (ℓ "i") = grey ∧ ℓ "k" = m.M

/-- The other branch. -/
def Ψnot : Edge → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") ∧ 0 < ℓ "k" ∧ Scan' m (ℓ "i") (ℓ "k")

/-- Before `i := (i + 1) mod M`. -/
def Ψnext : Edge → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") ∧ Scan m ((ℓ "i" + 1) % m.M) (ℓ "k")

theorem Ψsh_m2 : M2Stable Ψsh :=
  fun _ _ _ _ _ _ _ hpn h hΨ => ⟨(m2_trans hpn h).noBlack hΨ.1, (m2_trans hpn h).rootsShaded hΨ.2⟩

theorem Ψi_m2 : M2Stable Ψi := fun _ _ _ _ ℓ hwf hc hpn h hΨ =>
  ⟨Ψsh_m2 _ _ _ _ ℓ hwf hc hpn h hΨ.1, hΨ.2⟩

theorem Ψinv_m2 : M2Stable Ψinv := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.m2 hwf hc hpn h, (m2_trans hpn h).scan hΨ.2⟩

theorem Ψbody_m2 : M2Stable Ψbody := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨Ψinv_m2 _ _ _ _ _ hwf hc hpn h hΨ.1, hΨ.2⟩

theorem Ψread_m2 : M2Stable Ψread := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.m2 hwf hc hpn h, hΨ.2.1, fun e => (m2_trans hpn h).grey (hΨ.2.2.1 e),
    fun e => (m2_trans hpn h).scan' (hΨ.2.2.2 e)⟩

theorem Ψgrey_m2 : M2Stable Ψgrey := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.m2 hwf hc hpn h, (m2_trans hpn h).grey hΨ.2⟩

theorem Ψc1_m2 : M2Stable Ψc1 := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.m2 hwf hc hpn h, (m2_trans hpn h).grey hΨ.2.1, by rw [(m2_trans hpn h).M]; exact hΨ.2.2⟩

theorem Ψnot_m2 : M2Stable Ψnot := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.m2 hwf hc hpn h, hΨ.2.1, (m2_trans hpn h).scan' hΨ.2.2⟩

theorem Ψnext_m2 : M2Stable Ψnext := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.m2 hwf hc hpn h, by rw [(m2_trans hpn h).M]; exact (m2_trans hpn h).scan hΨ.2⟩

/-! ## C1, atomic -/

theorem ColOk.setCol {g : Mem} (h : g.ColOk) {j c : Int}
    (hc : c = white ∨ c = grey ∨ c = black) : (g.setCol j c).ColOk := by
  intro x hx
  rw [Graph.Mem.col_setCol]
  split
  · exact hc
  · exact h x hx

theorem reachable_C1 {g : Mem} {i x : Int} : Reachable (g.C1 i) x ↔ Reachable g x := by
  simp only [Graph.Mem.C1, Graph.reachable_setCol, Graph.reachable_shade]

@[simp] theorem M_C1 {g : Mem} {i : Int} : (g.C1 i).M = g.M := by simp [Graph.Mem.C1]

@[simp] theorem R_C1 {g : Mem} {i : Int} : (g.C1 i).R = g.R := by simp [Graph.Mem.C1]

theorem rootsShaded_C1 {g : Mem} (h : g.RootsShaded) (i : Int) : (g.C1 i).RootsShaded := by
  intro x hx
  simp only [Graph.Mem.C1, Graph.Mem.col_setCol]
  split
  · decide
  · exact Graph.RootsShaded.shade (Graph.RootsShaded.shade h _) _ x
      (by simpa [Graph.Mem.root, R_C1] using hx)

/-- The facts a shading leaves, for the next step's evaluation. -/
theorem shadeSt_facts {σ : State} {j : Int} (hb : Base σ.glob) (hj : (Mem.of σ.glob).node j) :
    Base (shadeSt σ j).glob ∧ Mem.of (shadeSt σ j).glob = (Mem.of σ.glob).shade j ∧
      (shadeSt σ j).loc = σ.loc ∧ (shadeSt σ j).glob.vars = σ.glob.vars ∧
      (∀ a : GAVar, a ≠ "col" → (shadeSt σ j).glob.arrs a = σ.glob.arrs a) :=
  ⟨base_shadeSt hb hj.1 (col_bound hb hj), of_shadeSt hj.1 (col_bound hb hj), shadeSt_loc,
    shadeSt_vars, fun _ ha => shadeSt_arrs ha⟩

/-- C1's body on a node `i` (`C1Coarse`): the memory becomes `C1 i`. -/
theorem c1_wp {F : ProcTable} {Γ : Contracts} {σ : State} (hb : Base σ.glob)
    (hn : (Mem.of σ.glob).node (σ.loc "i")) :
    WpD F Γ (shade (A "left" (V "i")) ;; shade (A "right" (V "i")) ;; "col"⟦V "i"⟧ ::= .lit black)
      (okOnly fun τ => Base τ.glob ∧ Mem.of τ.glob = (Mem.of σ.glob).C1 (σ.loc "i") ∧
        τ.loc = σ.loc ∧ τ.glob.vars = σ.glob.vars ∧
        τ.glob.arrs "mreach" = σ.glob.arrs "mreach") σ := by
  obtain ⟨hl, hr⟩ := hb.wf.2.2 _ hn
  refine WpD.seq_ok (shade_wp (eval_node hb (.inl rfl) rfl hn) hl.1 (col_bound hb hl))
    fun σ₁ h₁ => ?_
  subst h₁
  obtain ⟨hb₁, hm₁, hl₁, hv₁, ha₁⟩ := shadeSt_facts (j := cellN σ.glob "left" (σ.loc "i")) hb hl
  generalize shadeSt σ (cellN σ.glob "left" (σ.loc "i")) = σ₁ at hb₁ hm₁ hl₁ hv₁ ha₁ ⊢
  have hn₁ : (Mem.of σ₁.glob).node (σ.loc "i") := by rw [hm₁]; simpa [Mem.node] using hn
  have hr₁ : (Mem.of σ₁.glob).node ((Mem.of σ.glob).right (σ.loc "i")) := by
    rw [hm₁]; simpa [Mem.node] using hr
  have eR : evalExpr (A "right" (V "i")) σ₁ = .ok ((Mem.of σ.glob).right (σ.loc "i")) := by
    rw [eval_node hb₁ (.inr (.inl rfl)) (by simp [evalExpr, hl₁]) hn₁]
    simp [Mem.of, cellN, ha₁ "right" (by decide)]
  refine WpD.seq_ok (shade_wp eR hr.1 (col_bound hb₁ hr₁)) fun σ₂ h₂ => ?_
  subst h₂
  obtain ⟨hb₂, hm₂, hl₂, hv₂, ha₂⟩ :=
    shadeSt_facts (j := (Mem.of σ.glob).right (σ.loc "i")) hb₁ hr₁
  generalize shadeSt σ₁ ((Mem.of σ.glob).right (σ.loc "i")) = σ₂ at hb₂ hm₂ hl₂ hv₂ ha₂ ⊢
  have hiM : σ.loc "i" < σ₂.glob.vars "M" := by rw [hv₂, hv₁]; exact hn.2
  have hil := col_bound hb₂ (j := σ.loc "i") ⟨hn.1, hiM⟩
  refine .store (show evalExpr (V "i") σ₂ = .ok (σ.loc "i") by simp [evalExpr, hl₂, hl₁]) rfl
    hn.1 hil ?_
  obtain ⟨hb₃, hm₃⟩ := base_store_col (σ := σ₂) (k := σ.loc "i") (v := black) hb₂ hn.1 hiM
    (.inr (.inr rfl))
  refine ⟨hb₃, ?_, by simp [hl₂, hl₁], by simp [hv₂, hv₁], ?_⟩
  · rw [hm₃, hm₂, hm₁]; rfl
  · rw [arrs_updArr_ne (by decide), ha₂ _ (by decide), ha₁ _ (by decide)]

/-! ## The derivation, statement by statement -/

section Steps

variable {F : ProcTable} {Γ : RGTable Gh}

/-- `i := 0; k := M`: P1 gives P2 and P3, and the scan's argument holds
    with `k = M`. -/
theorem step_init :
    Triple F Γ Gm Gc (Asn Ψsh) (CMD ("i" ::= 0 ;; "k" ::= M)) (Asn Ψinv) (fun _ => Never) := by
  refine Triple.seq (M := Asn Ψi) (assign_local Ψsh_m2 fun _ _ _ hΨ => ⟨0, rfl, hΨ, by simp [upd]⟩)
    (assign_local Ψi_m2 fun g σ hI hΨ => ⟨σ.glob.vars "M", rfl, ?_⟩)
  obtain ⟨⟨hnb, hr⟩, hi⟩ := hΨ
  have hwf := hI.1.wf
  have h1 := P1.of_noBlack hnb
  have h2 : P2 (Mem.of σ.glob) := Graph.P2.of_P1 hwf hI.1.colOk hr h1
  have h0 : 0 < (Mem.of σ.glob).M := by have := hwf.1; have := hwf.2.1; omega
  have hi' : upd σ.loc "k" (σ.glob.vars "M") "i" = 0 := by simpa [upd] using hi
  have hk' : upd σ.loc "k" (σ.glob.vars "M") "k" = (Mem.of σ.glob).M := by simp [upd]
  simp only [Ψinv]
  rw [hi', hk']
  exact ⟨⟨hr, h2, P3.of_P1 h1 g, Int.le_refl 0, h0, by omega, Int.le_refl _⟩, Scan.of_P2 h2 0⟩

/-- `c := col[i]`. -/
theorem step_read :
    Triple F Γ Gm Gc (Asn Ψbody) (CMD ("c" ::= A "col" (V "i"))) (Asn Ψread) (fun _ => Never) := by
  refine assign_local Ψbody_m2 fun g σ hI hΨ => ?_
  obtain ⟨⟨hm, hS⟩, hk⟩ := hΨ
  obtain ⟨_, _, _, hi0, hiM, _, _⟩ := id hm
  refine ⟨_, eval_node hI.1 (.inr (.inr rfl)) rfl ⟨hi0, hiM⟩, ?_⟩
  have hcol : (Mem.of σ.glob).col (σ.loc "i") = cellN σ.glob "col" (σ.loc "i") := rfl
  have ei : upd σ.loc "c" (cellN σ.glob "col" (σ.loc "i")) "i" = σ.loc "i" := by simp [upd]
  have ek : upd σ.loc "c" (cellN σ.glob "col" (σ.loc "i")) "k" = σ.loc "k" := by simp [upd]
  have ec : upd σ.loc "c" (cellN σ.glob "col" (σ.loc "i")) "c" =
      cellN σ.glob "col" (σ.loc "i") := by simp [upd]
  simp only [Ψread]
  rw [ei, ek, ec]
  exact ⟨hm, hk, fun e => by rw [hcol]; exact e, fun e => Scan.scan' hS (by rw [hcol]; exact e)⟩

/-- `k := M` in the grey branch. -/
theorem step_kM' :
    Triple F Γ Gm Gc (Asn Ψgrey) (CMD ("k" ::= M)) (Asn Ψc1) (fun _ => Never) := by
  refine assign_local Ψgrey_m2 fun g σ hI hΨ => ⟨σ.glob.vars "M", rfl, ?_⟩
  obtain ⟨⟨hr, h2, h3, hi0, hiM, hk0, hkM⟩, hg⟩ := hΨ
  have ei : upd σ.loc "k" (σ.glob.vars "M") "i" = σ.loc "i" := by simp [upd]
  have ek : upd σ.loc "k" (σ.glob.vars "M") "k" = (Mem.of σ.glob).M := by simp [upd]
  simp only [Ψc1]
  rw [ei, ek]
  exact ⟨⟨hr, h2, h3, hi0, hiM, by omega, Int.le_refl _⟩, hg, rfl⟩

/-- C1, atomic. -/
theorem step_c1 : Triple F Γ Gm Gc (Asn Ψc1) C1Coarse (Asn Ψnext) (fun _ => Never) := by
  refine Triple.atomic (Asn.stable Ψc1_m2) (fun _ _ => Stable.const _) fun g σ hp => ?_
  obtain ⟨hI, ⟨hr, h2, h3, hi0, hiM, hk0, hkM⟩, hg, hk⟩ := hp
  refine atomicPost_of_wp (c1_wp hI.1 ⟨hi0, hiM⟩) fun τ ⟨hb', hm, hl, hv, hmr⟩ => ?_
  have hreach : ∀ x, Reachable (Mem.of σ.glob) x → Reachable (Mem.of τ.glob) x :=
    fun x hx => by rw [hm]; exact reachable_C1.2 hx
  have hI' : I g τ := ⟨hb', hreach _ hI.2⟩
  refine ⟨g, .of_gu (Gc.intro hb' hreach hmr (by rw [hv]) (by rw [hv])), hI', ?_⟩
  simp only [Ψnext]
  rw [hm, hl]
  refine ⟨⟨rootsShaded_C1 hr _, Graph.P2.C1 h2 hg, Graph.P3.C1 h3 hg, hi0, by rw [M_C1]; exact hiM,
    hk0, by rw [M_C1]; exact hkM⟩, ?_⟩
  have := Scan.of_P2 (Graph.P2.C1 h2 hg) ((σ.loc "i" + 1) % (Mem.of σ.glob).M)
  rw [hk]
  simp only [M_C1] at this ⊢
  exact this

/-- `k := k - 1`. -/
theorem step_dec :
    Triple F Γ Gm Gc (Asn Ψnot) (CMD ("k" ::= V "k" - 1)) (Asn Ψnext) (fun _ => Never) := by
  refine assign_local Ψnot_m2 fun g σ hI hΨ => ⟨σ.loc "k" - 1, rfl, ?_⟩
  obtain ⟨⟨hr, h2, h3, hi0, hiM, hk0, hkM⟩, hk, hS⟩ := hΨ
  have ei : upd σ.loc "k" (σ.loc "k" - 1) "i" = σ.loc "i" := by simp [upd]
  have ek : upd σ.loc "k" (σ.loc "k" - 1) "k" = σ.loc "k" - 1 := by simp [upd]
  simp only [Ψnext]
  rw [ei, ek]
  exact ⟨⟨hr, h2, h3, hi0, hiM, by omega, by omega⟩, hS.next hi0 hiM hk hkM⟩

/-- `i := (i + 1) mod M`. -/
theorem step_inc :
    Triple F Γ Gm Gc (Asn Ψnext) (CMD ("i" ::= (V "i" + 1) % M)) (Asn Ψinv) (fun _ => Never) := by
  refine assign_local Ψnext_m2 fun g σ hI hΨ => ?_
  obtain ⟨⟨hr, h2, h3, hi0, hiM, hk0, hkM⟩, hS⟩ := hΨ
  have hM0 : σ.glob.vars "M" ≠ 0 := by
    have h1 := hI.1.wf.1; have h2 := hI.1.wf.2.1; simp only [Mem.of_R, Mem.of_M] at h1 h2; omega
  refine ⟨(σ.loc "i" + 1) % σ.glob.vars "M", by simp [evalExpr, M, IntBinOp.apply, hM0], ?_⟩
  have ei : upd σ.loc "i" ((σ.loc "i" + 1) % σ.glob.vars "M") "i" =
      (σ.loc "i" + 1) % (Mem.of σ.glob).M := by simp [upd]
  have ek : upd σ.loc "i" ((σ.loc "i" + 1) % σ.glob.vars "M") "k" = σ.loc "k" := by simp [upd]
  simp only [Ψinv]
  rw [ei, ek]
  have hi' := succ_emod hi0 hiM
  refine ⟨⟨hr, h2, h3, ?_, ?_, hk0, hkM⟩, hS⟩ <;> rw [hi'] <;> split <;> omega

/-- The test `c = grey` and its branches. -/
theorem step_if :
    Triple F Γ Gm Gc (Asn Ψread)
      (CIF (V "c" ==? .lit grey) (CMD ("k" ::= M) ;;; C1Coarse) (CMD ("k" ::= V "k" - 1)))
      (Asn Ψnext) (fun _ => Never) := by
  refine Triple.ite (Asn.stable Ψread_m2) (fun g σ hp =>
    ⟨_, eval_eq rfl rfl, fun hv => ?_, fun hv => ?_⟩)
    (Triple.seq step_kM' step_c1) step_dec
  · obtain ⟨hI, hm, -, hg, -⟩ := hp
    exact ⟨hI, hm, hg (of_decide_eq_true hv)⟩
  · obtain ⟨hI, hm, hk, -, hS⟩ := hp
    exact ⟨hI, hm, hk, hS (of_decide_eq_false hv)⟩

end Steps

/-- The marking phase: at `k = 0` every node has been examined, and none
    is grey. -/
theorem mark_rg {F : ProcTable} {Γ : RGTable Gh} :
    Triple F Γ Gm Gc Shaded (markingCycle C1Coarse) Marked (fun _ => Never) := by
  refine Triple.seq (M := Asn Ψinv) (step_init.pre (Asn.stable Ψsh_m2) fun g σ h =>
    ⟨h.1, h.2.1, h.2.2⟩) ?_
  refine Triple.whileDo (P₁ := Asn Ψbody) (Asn.stable Ψinv_m2) (fun g σ hp =>
    ⟨_, eval_lt rfl rfl, fun hv => ⟨hp.1, hp.2, by simpa using hv⟩, fun hv => ?_⟩)
    (Triple.seq step_read (Triple.seq step_if step_inc))
  obtain ⟨hI, ⟨-, -, -, hi0, hiM, hk0, -⟩, hS⟩ := hp
  have hk : σ.loc "k" = 0 := by simp at hv; omega
  rw [hk] at hS
  exact ⟨hI, hS.done hI.1 hi0 hiM⟩

end LHL.Conc.Programs.OnTheFlyGC.CoarseRG
