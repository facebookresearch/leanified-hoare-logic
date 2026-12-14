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
  (`i := 0; k := M` and the marking cycle, with C1.1 … C1.5), for the
  fine-grained solution (`FineRGDefs.lean`).  Ported from Leanified's
  `FineRGMark.lean`.

  The assertions are `I` and a fact of the ghost, the memory and the
  collector's locals (`Asn`), after Leanified's `FineInv.lean`: the
  coarse-grained proof's (`CoarseRGMark.lean`) with P2 ∧ P3 replaced by
  `Graph.Fine.Inv` at the collector's position in C1, pending as the ghost
  says, for the ghost's edge (`Mk`).

  Each is stable under the mutator's guarantee by one lemma
  (`Asn.stable`): an M2.1, M2.2 or skipped M2.2 shades a reachable node or
  none and makes no node reachable (`Trans`), and keeps `Inv` at every
  position (`inv_mut`, by `Inv.M21`, `Inv.M22`, `Inv.M22_skip`).  The
  collector's steps: assignments to locals, the atomic shadings C1.2 and
  C1.4, and the store C1.5, each keeping the ghost and reachability.
-/
import LHLConc.Programs.OnTheFlyGC.FineRGDefs

namespace LHL.Conc.Programs.OnTheFlyGC.FineRG

open LHL LHL.Conc LHL.Conc.RG LHL.WP
open Graph (Mem Reachable Edge cellN)
open Graph.Fine (CPos)

/-! ## The mutator's steps on the memory -/

/-- `g` becomes `g'`: every colour stays or a white reachable node turns
    grey, and no node is made reachable. -/
structure Trans (g g' : Mem) : Prop where
  M : g'.M = g.M
  R : g'.R = g.R
  col : ∀ j, g'.col j = g.col j ∨ (g.col j = white ∧ g'.col j = grey ∧ Reachable g j)
  reach : ∀ {y}, Reachable g' y → Reachable g y

namespace Trans

variable {g g' : Mem}

theorem grey (t : Trans g g') {j : Int} (h : g.col j = grey) : g'.col j = grey := by
  rcases t.col j with e | ⟨hw, -, -⟩
  · rw [e, h]
  · rw [h] at hw; exact absurd hw (by decide)

theorem noBlack (t : Trans g g') (h : NoBlack g) : NoBlack g' := by
  intro j hj hb
  refine h j (by simpa [Mem.node, t.M] using hj) ?_
  rcases t.col j with e | ⟨-, hg, -⟩
  · rw [← e]; exact hb
  · rw [hg] at hb; exact absurd hb (by decide)

theorem rootsShaded (t : Trans g g') (h : g.RootsShaded) : g'.RootsShaded := by
  intro j hj hw
  refine h j (by simpa [Mem.root, t.R] using hj) ?_
  rcases t.col j with e | ⟨-, hg, -⟩
  · rw [← e]; exact hw
  · rw [hg] at hw; exact absurd hw (by decide)

/-- In the marking phase's target state no colour changes, and nothing
    becomes reachable. -/
theorem target (t : Trans g g') (h : g.NoGrey ∧ g.NoWhiteReach) :
    g'.NoGrey ∧ g'.NoWhiteReach := by
  have hc : ∀ j, g'.col j = g.col j := fun j => by
    rcases t.col j with e | ⟨hw, -, hr⟩
    · exact e
    · exact absurd hw (h.2 j hr)
  exact ⟨fun j hg => h.1 j (by rwa [← hc]), fun j hj hw => h.2 j (t.reach hj) (by rwa [← hc])⟩

theorem seen (t : Trans g g') {i k y : Int} : Seen g' i k y ↔ Seen g i k y := by
  simp only [Seen, t.M]

theorem scan (t : Trans g g') {i k : Int} (h : Scan g i k) : Scan g' i k := by
  rcases h with h | ⟨y, hy, hg⟩
  · exact .inl (t.target h)
  · exact .inr ⟨y, fun h => hy (t.seen.1 h), t.grey hg⟩

theorem scan' (t : Trans g g') {i k : Int} (h : Scan' g i k) : Scan' g' i k := by
  rcases h with h | ⟨y, hy, hyi, hg⟩
  · exact .inl (t.target h)
  · exact .inr ⟨y, fun h => hy (t.seen.1 h), hyi, t.grey hg⟩

theorem node (t : Trans g g') {j : Int} (h : g.node j) : g'.node j := by
  simpa [Mem.node, t.M] using h

end Trans

/-- A mutator step from a memory whose last edge's source is reachable. -/
theorem mut_trans {m m' : Mem} {g g' : Gh} (hpn : Reachable m g.1.1) (h : MutAct m g m' g') :
    Trans m m' := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, e, t, -, ht, rfl, -⟩ | ⟨-, rfl, -⟩
  · have hx : Reachable m (m.tgt g.1) := Reachable.step g.1.2 hpn
    refine ⟨Graph.Mem.M_shade, Graph.Mem.R_shade, fun j => ?_,
      fun hy => Graph.reachable_shade.1 hy⟩
    rw [Graph.Mem.col_shade]
    split
    · rename_i hj
      obtain ⟨rfl, hw⟩ := hj
      exact .inr ⟨hw, rfl, hx⟩
    · exact .inl rfl
  · exact ⟨by simp, by simp, fun j => .inl (by rw [Graph.Mem.col_redirect]),
      fun hy => Graph.Reachable.of_redirect ht hy⟩
  · exact ⟨rfl, rfl, fun _ => .inl rfl, id⟩

/-- A mutator step keeps `Graph.Fine.Inv` at every position, the ghost
    updated. -/
theorem inv_mut {m m' : Mem} {g g' : Gh} (hwf : m.WF) (hc : m.ColOk) {i : Int} {p : CPos}
    (h : MutAct m g m' g') (hI : Graph.Fine.Inv m i g.2 g.1 p) :
    Graph.Fine.Inv m' i g'.2 g'.1 p := by
  rcases h with ⟨h2, rfl, rfl⟩ | ⟨h2, e, t, hn, ht, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
  · rw [h2] at hI; exact Graph.Fine.Inv.M21 hI
  · rw [h2] at hI; exact Graph.Fine.Inv.M22 hwf hc hn ht hI
  · rw [h2] at hI; exact Graph.Fine.Inv.M22_skip hI

/-! ## Assertions and their stability -/

/-- `I`, and a fact `Ψ` of the ghost, the memory and the collector's
    locals. -/
def Asn (Ψ : Gh → Mem → (Var → Int) → Prop) : GAssn Gh :=
  fun g σ => I g σ ∧ Ψ g (Mem.of σ.glob) σ.loc

/-- `Ψ` survives a mutator step from a memory where `Inv` holds. -/
def M2Stable (Ψ : Gh → Mem → (Var → Int) → Prop) : Prop :=
  ∀ g m g' m' ℓ, m.WF → m.ColOk → Reachable m g.1.1 → MutAct m g m' g' → Ψ g m ℓ → Ψ g' m' ℓ

theorem Asn.stable {Ψ : Gh → Mem → (Var → Int) → Prop} (h : M2Stable Ψ) : Stable Gm (Asn Ψ) := by
  rintro g σ g' γ' ⟨hI, hΨ⟩ ⟨hm2, -, -, -, hII⟩
  exact ⟨hII hI, h g _ g' _ _ hI.1.wf hI.1.colOk hI.2 hm2 hΨ⟩

/-- An assignment to a collector's local, from `Asn Ψ` to `Asn Ψ'`. -/
theorem assign_local {F : ProcTable} {Γ : RGTable Gh} {Ψ Ψ' : Gh → Mem → (Var → Int) → Prop}
    {x : Var} {e : Expr} (hs : M2Stable Ψ)
    (h : ∀ g σ, I g σ → Ψ g (Mem.of σ.glob) σ.loc →
      ∃ v, evalExpr e σ = .ok v ∧ Ψ' g (Mem.of σ.glob) (upd σ.loc x v)) :
    Triple F Γ Gm Gc (Asn Ψ) (.basic (.lassign x e)) (Asn Ψ') (fun _ => Never) :=
  Triple.lassign (Asn.stable hs) fun g σ ⟨hI, hΨ⟩ => by
    obtain ⟨v, he, h'⟩ := h g σ hI hΨ
    exact ⟨v, he, g, .updLocal, hI, h'⟩

/-- The marking cycle's invariant at node `i` with counter `k`, the
    collector at position `p`, pending and the last edge as the ghost `g`
    says. -/
def Mk (g : Gh) (m : Mem) (i k : Int) (p : CPos) : Prop :=
  Graph.Fine.Inv m i g.2 g.1 p ∧ 0 ≤ i ∧ i < m.M ∧ 0 ≤ k ∧ k ≤ m.M

theorem Mk.mut {g g' : Gh} {m m' : Mem} {i k : Int} {p : CPos} (hwf : m.WF) (hc : m.ColOk)
    (hpn : Reachable m g.1.1) (h : MutAct m g m' g') (hk : Mk g m i k p) : Mk g' m' i k p := by
  obtain ⟨h1, h2⟩ := hk
  exact ⟨inv_mut hwf hc h h1, by rw [(mut_trans hpn h).M]; exact h2⟩

/-- Before `i := 0`. -/
def Ψsh : Gh → Mem → (Var → Int) → Prop := fun _ m _ => NoBlack m ∧ m.RootsShaded

/-- After `i := 0`. -/
def Ψi : Gh → Mem → (Var → Int) → Prop := fun _ m ℓ => (NoBlack m ∧ m.RootsShaded) ∧ ℓ "i" = 0

/-- The loop invariant. -/
def Ψinv : Gh → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") .scan ∧ Scan m (ℓ "i") (ℓ "k")

/-- The loop body's precondition. -/
def Ψbody : Gh → Mem → (Var → Int) → Prop := fun g m ℓ => Ψinv g m ℓ ∧ 0 < ℓ "k"

/-- After `c := col[i]`. -/
def Ψread : Gh → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") .scan ∧ 0 < ℓ "k" ∧ (ℓ "c" = grey → m.col (ℓ "i") = grey) ∧
    (ℓ "c" ≠ grey → Scan' m (ℓ "i") (ℓ "k"))

/-- The grey branch. -/
def Ψgrey : Gh → Mem → (Var → Int) → Prop := fun g m ℓ => Mk g m (ℓ "i") (ℓ "k") .grey

/-- Before C1.1. -/
def Ψc1 : Gh → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") .grey ∧ ℓ "k" = m.M

/-- After C1.1. -/
def Ψ11 : Gh → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") (.m1 (ℓ "m1")) ∧ ℓ "k" = m.M ∧ m.node (ℓ "m1")

/-- After C1.2. -/
def Ψ12 : Gh → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") .left ∧ ℓ "k" = m.M

/-- After C1.3. -/
def Ψ13 : Gh → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") (.m2 (ℓ "m2")) ∧ ℓ "k" = m.M ∧ m.node (ℓ "m2")

/-- After C1.4. -/
def Ψ14 : Gh → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") .both ∧ ℓ "k" = m.M

/-- The other branch. -/
def Ψnot : Gh → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") .scan ∧ 0 < ℓ "k" ∧ Scan' m (ℓ "i") (ℓ "k")

/-- Before `i := (i + 1) mod M`. -/
def Ψnext : Gh → Mem → (Var → Int) → Prop := fun g m ℓ =>
  Mk g m (ℓ "i") (ℓ "k") .scan ∧ Scan m ((ℓ "i" + 1) % m.M) (ℓ "k")

theorem Ψsh_m2 : M2Stable Ψsh := fun _ _ _ _ _ _ _ hpn h hΨ =>
  ⟨(mut_trans hpn h).noBlack hΨ.1, (mut_trans hpn h).rootsShaded hΨ.2⟩

theorem Ψi_m2 : M2Stable Ψi := fun _ _ _ _ ℓ hwf hc hpn h hΨ =>
  ⟨Ψsh_m2 _ _ _ _ ℓ hwf hc hpn h hΨ.1, hΨ.2⟩

theorem Ψinv_m2 : M2Stable Ψinv := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.mut hwf hc hpn h, (mut_trans hpn h).scan hΨ.2⟩

theorem Ψbody_m2 : M2Stable Ψbody := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨Ψinv_m2 _ _ _ _ _ hwf hc hpn h hΨ.1, hΨ.2⟩

theorem Ψread_m2 : M2Stable Ψread := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.mut hwf hc hpn h, hΨ.2.1, fun e => (mut_trans hpn h).grey (hΨ.2.2.1 e),
    fun e => (mut_trans hpn h).scan' (hΨ.2.2.2 e)⟩

theorem Ψgrey_m2 : M2Stable Ψgrey := fun _ _ _ _ _ hwf hc hpn h hΨ => Mk.mut hwf hc hpn h hΨ

theorem Ψc1_m2 : M2Stable Ψc1 := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.mut hwf hc hpn h, by rw [(mut_trans hpn h).M]; exact hΨ.2⟩

theorem Ψ11_m2 : M2Stable Ψ11 := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.mut hwf hc hpn h, by rw [(mut_trans hpn h).M]; exact hΨ.2.1, (mut_trans hpn h).node hΨ.2.2⟩

theorem Ψ12_m2 : M2Stable Ψ12 := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.mut hwf hc hpn h, by rw [(mut_trans hpn h).M]; exact hΨ.2⟩

theorem Ψ13_m2 : M2Stable Ψ13 := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.mut hwf hc hpn h, by rw [(mut_trans hpn h).M]; exact hΨ.2.1, (mut_trans hpn h).node hΨ.2.2⟩

theorem Ψ14_m2 : M2Stable Ψ14 := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.mut hwf hc hpn h, by rw [(mut_trans hpn h).M]; exact hΨ.2⟩

theorem Ψnot_m2 : M2Stable Ψnot := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.mut hwf hc hpn h, hΨ.2.1, (mut_trans hpn h).scan' hΨ.2.2⟩

theorem Ψnext_m2 : M2Stable Ψnext := fun _ _ _ _ _ hwf hc hpn h hΨ =>
  ⟨hΨ.1.mut hwf hc hpn h, by rw [(mut_trans hpn h).M]; exact (mut_trans hpn h).scan hΨ.2⟩

/-- With `k = M` the scan's argument holds at `scan`: a grey node, or none
    and the target state. -/
theorem Scan.of_inv {g : Mem} {i : Int} {pend : Bool} {last : Edge}
    (h : Graph.Fine.Inv g i pend last .scan) (j : Int) : Scan g j g.M := by
  by_cases hx : ∃ x, g.col x = grey
  · obtain ⟨x, hx⟩ := hx
    exact .inr ⟨x, not_seen_M, hx⟩
  · have hng : g.NoGrey := fun x hg => hx ⟨x, hg⟩
    exact .inl ⟨hng, h.noWhiteReach hng⟩

/-! ## The derivation, statement by statement -/

section Steps

variable {F : ProcTable} {Γ : RGTable Gh}

/-- `i := 0; k := M`: no node black and every root shaded give `Inv` at
    `scan`, and the scan's argument holds with `k = M`. -/
theorem step_init :
    Triple F Γ Gm Gc (Asn Ψsh) (CMD ("i" ::= 0 ;; "k" ::= M)) (Asn Ψinv) (fun _ => Never) := by
  refine Triple.seq (M := Asn Ψi) (assign_local Ψsh_m2 fun _ _ _ hΨ => ⟨0, rfl, hΨ, by simp [upd]⟩)
    (assign_local Ψi_m2 fun g σ hI hΨ => ⟨σ.glob.vars "M", rfl, ?_⟩)
  obtain ⟨⟨hnb, hr⟩, hi⟩ := hΨ
  have hwf := hI.1.wf
  have hinv : Graph.Fine.Inv (Mem.of σ.glob) 0 g.2 g.1 .scan :=
    Graph.Fine.Inv.init hwf hI.1.colOk hr hnb 0 g.2 g.1
  have h0 : 0 < (Mem.of σ.glob).M := by have := hwf.1; have := hwf.2.1; omega
  have hi' : upd σ.loc "k" (σ.glob.vars "M") "i" = 0 := by simpa [upd] using hi
  have hk' : upd σ.loc "k" (σ.glob.vars "M") "k" = (Mem.of σ.glob).M := by simp [upd]
  simp only [Ψinv]
  rw [hi', hk']
  exact ⟨⟨hinv, Int.le_refl 0, h0, by omega, Int.le_refl _⟩, Scan.of_inv hinv 0⟩

/-- `c := col[i]`. -/
theorem step_read :
    Triple F Γ Gm Gc (Asn Ψbody) (CMD ("c" ::= A "col" (V "i"))) (Asn Ψread) (fun _ => Never) := by
  refine assign_local Ψbody_m2 fun g σ hI hΨ => ?_
  obtain ⟨⟨hm, hS⟩, hk⟩ := hΨ
  obtain ⟨_, hi0, hiM, _, _⟩ := id hm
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
theorem step_kM' : Triple F Γ Gm Gc (Asn Ψgrey) (CMD ("k" ::= M)) (Asn Ψc1) (fun _ => Never) := by
  refine assign_local Ψgrey_m2 fun g σ hI hΨ => ⟨σ.glob.vars "M", rfl, ?_⟩
  obtain ⟨hinv, hi0, hiM, hk0, hkM⟩ := hΨ
  have ei : upd σ.loc "k" (σ.glob.vars "M") "i" = σ.loc "i" := by simp [upd]
  have ek : upd σ.loc "k" (σ.glob.vars "M") "k" = (Mem.of σ.glob).M := by simp [upd]
  simp only [Ψc1]
  rw [ei, ek]
  exact ⟨⟨hinv, hi0, hiM, by omega, Int.le_refl _⟩, rfl⟩

/-- C1.1, `m1 := left[i]`. -/
theorem step_c11 :
    Triple F Γ Gm Gc (Asn Ψc1) (CMD ("m1" ::= A "left" (V "i"))) (Asn Ψ11) (fun _ => Never) := by
  refine assign_local Ψc1_m2 fun g σ hI hΨ => ?_
  obtain ⟨⟨hinv, hi0, hiM, hk0, hkM⟩, hk⟩ := hΨ
  refine ⟨_, eval_node hI.1 (.inl rfl) rfl ⟨hi0, hiM⟩, ?_⟩
  have ei : upd σ.loc "m1" (cellN σ.glob "left" (σ.loc "i")) "i" = σ.loc "i" := by simp [upd]
  have ek : upd σ.loc "m1" (cellN σ.glob "left" (σ.loc "i")) "k" = σ.loc "k" := by simp [upd]
  have em : upd σ.loc "m1" (cellN σ.glob "left" (σ.loc "i")) "m1" =
      (Mem.of σ.glob).left (σ.loc "i") := by simp [upd]; rfl
  simp only [Ψ11]
  rw [ei, ek, em]
  exact ⟨⟨Graph.Fine.Inv.C11 hinv, hi0, hiM, hk0, hkM⟩, hk, (hI.1.wf.2.2 _ ⟨hi0, hiM⟩).1⟩

/-- C1.3, `m2 := right[i]`. -/
theorem step_c13 :
    Triple F Γ Gm Gc (Asn Ψ12) (CMD ("m2" ::= A "right" (V "i"))) (Asn Ψ13) (fun _ => Never) := by
  refine assign_local Ψ12_m2 fun g σ hI hΨ => ?_
  obtain ⟨⟨hinv, hi0, hiM, hk0, hkM⟩, hk⟩ := hΨ
  refine ⟨_, eval_node hI.1 (.inr (.inl rfl)) rfl ⟨hi0, hiM⟩, ?_⟩
  have ei : upd σ.loc "m2" (cellN σ.glob "right" (σ.loc "i")) "i" = σ.loc "i" := by simp [upd]
  have ek : upd σ.loc "m2" (cellN σ.glob "right" (σ.loc "i")) "k" = σ.loc "k" := by simp [upd]
  have em : upd σ.loc "m2" (cellN σ.glob "right" (σ.loc "i")) "m2" =
      (Mem.of σ.glob).right (σ.loc "i") := by simp [upd]; rfl
  simp only [Ψ13]
  rw [ei, ek, em]
  exact ⟨⟨Graph.Fine.Inv.C13 hinv, hi0, hiM, hk0, hkM⟩, hk, (hI.1.wf.2.2 _ ⟨hi0, hiM⟩).2⟩

/-- An atomic `shade x`, `x` a local holding a node: the ghost and
    reachability kept, the memory shaded. -/
theorem shade_local {Ψ Ψ' : Gh → Mem → (Var → Int) → Prop} {x : Var} (hs : M2Stable Ψ)
    (hn : ∀ g σ, I g σ → Ψ g (Mem.of σ.glob) σ.loc → (Mem.of σ.glob).node (σ.loc x))
    (h : ∀ g σ, I g σ → Ψ g (Mem.of σ.glob) σ.loc →
      Ψ' g ((Mem.of σ.glob).shade (σ.loc x)) σ.loc) :
    Triple F Γ Gm Gc (Asn Ψ) (ATOMIC (shade (V x))) (Asn Ψ') (fun _ => Never) := by
  refine Triple.atomic (Asn.stable hs) (fun _ _ => Stable.const _) fun g σ hp => ?_
  obtain ⟨hI, hΨ⟩ := hp
  have hj := hn g σ hI hΨ
  have hl := col_bound hI.1 hj
  refine atomicPost_of_wp (shade_wp rfl hj.1 hl) fun τ hτ => ?_
  subst hτ
  have hm := of_shadeSt hj.1 hl
  have hreach : ∀ y, Reachable (Mem.of σ.glob) y → Reachable (Mem.of (shadeSt σ (σ.loc x)).glob) y :=
    fun y hy => by rw [hm]; exact Graph.reachable_shade.2 hy
  have hb' := base_shadeSt hI.1 hj.1 hl
  refine ⟨g, .of_gu (Gc.intro hb' hreach (shadeSt_arrs (by decide)) (by simp) (by simp)),
    ⟨hb', hreach _ hI.2⟩, ?_⟩
  show Ψ' g (Mem.of (shadeSt σ (σ.loc x)).glob) (shadeSt σ (σ.loc x)).loc
  rw [hm, shadeSt_loc]
  exact h g σ hI hΨ

/-- C1.2, `⟨shade m1⟩`. -/
theorem step_c12 : Triple F Γ Gm Gc (Asn Ψ11) (ATOMIC (shade (V "m1"))) (Asn Ψ12) (fun _ => Never) :=
  shade_local Ψ11_m2 (fun _ _ _ hΨ => hΨ.2.2) fun _ _ _ ⟨⟨hinv, hi0, hiM, hk0, hkM⟩, hk, _⟩ =>
    ⟨⟨Graph.Fine.Inv.C12 hinv, hi0, by rw [Graph.Mem.M_shade]; exact hiM, hk0,
      by rw [Graph.Mem.M_shade]; exact hkM⟩, by rw [Graph.Mem.M_shade]; exact hk⟩

/-- C1.4, `⟨shade m2⟩`. -/
theorem step_c14 : Triple F Γ Gm Gc (Asn Ψ13) (ATOMIC (shade (V "m2"))) (Asn Ψ14) (fun _ => Never) :=
  shade_local Ψ13_m2 (fun _ _ _ hΨ => hΨ.2.2) fun _ _ _ ⟨⟨hinv, hi0, hiM, hk0, hkM⟩, hk, _⟩ =>
    ⟨⟨Graph.Fine.Inv.C14 hinv, hi0, by rw [Graph.Mem.M_shade]; exact hiM, hk0,
      by rw [Graph.Mem.M_shade]; exact hkM⟩, by rw [Graph.Mem.M_shade]; exact hk⟩

/-- C1.5, `col[i] := black`: `Inv` back at `scan`, and with `k = M` the
    scan's argument for the next node. -/
theorem step_c15 :
    Triple F Γ Gm Gc (Asn Ψ14) (CMD ("col"⟦V "i"⟧ ::= .lit black)) (Asn Ψnext) (fun _ => Never) := by
  refine Triple.store (Asn.stable Ψ14_m2) fun g σ hp => ?_
  obtain ⟨hI, ⟨hinv, hi0, hiM, hk0, hkM⟩, hk⟩ := hp
  have hiM' : σ.loc "i" < σ.glob.vars "M" := hiM
  obtain ⟨hb', hm⟩ := base_store_col (σ := σ) (v := black) hI.1 hi0 hiM' (.inr (.inr rfl))
  have hreach : ∀ y, Reachable (Mem.of σ.glob) y →
      Reachable (Mem.of (σ.updArr "col" ((σ.glob.arrs "col").set (σ.loc "i").toNat black)).glob) y :=
    fun y hy => by rw [hm]; exact Graph.reachable_setCol.2 hy
  refine ⟨σ.loc "i", black, rfl, rfl, hi0, col_bound hI.1 ⟨hi0, hiM⟩, g,
    .of_gu (Gc.intro hb' hreach (arrs_updArr_ne (by decide)) rfl rfl), ⟨hb', hreach _ hI.2⟩, ?_⟩
  have hinv' := Graph.Fine.Inv.C15 (i' := σ.loc "i") ⟨hi0, hiM⟩ hinv
  show Ψnext g _ σ.loc
  rw [hm]
  refine ⟨⟨hinv', hi0, hiM, hk0, hkM⟩, ?_⟩
  have := Scan.of_inv hinv' ((σ.loc "i" + 1) % (Mem.of σ.glob).M)
  rw [hk]
  exact this

/-- `k := k - 1`. -/
theorem step_dec :
    Triple F Γ Gm Gc (Asn Ψnot) (CMD ("k" ::= V "k" - 1)) (Asn Ψnext) (fun _ => Never) := by
  refine assign_local Ψnot_m2 fun g σ hI hΨ => ⟨σ.loc "k" - 1, rfl, ?_⟩
  obtain ⟨⟨hinv, hi0, hiM, hk0, hkM⟩, hk, hS⟩ := hΨ
  have ei : upd σ.loc "k" (σ.loc "k" - 1) "i" = σ.loc "i" := by simp [upd]
  have ek : upd σ.loc "k" (σ.loc "k" - 1) "k" = σ.loc "k" - 1 := by simp [upd]
  simp only [Ψnext]
  rw [ei, ek]
  exact ⟨⟨hinv, hi0, hiM, by omega, by omega⟩, hS.next hi0 hiM hk hkM⟩

/-- `i := (i + 1) mod M`. -/
theorem step_inc :
    Triple F Γ Gm Gc (Asn Ψnext) (CMD ("i" ::= (V "i" + 1) % M)) (Asn Ψinv) (fun _ => Never) := by
  refine assign_local Ψnext_m2 fun g σ hI hΨ => ?_
  obtain ⟨⟨hinv, hi0, hiM, hk0, hkM⟩, hS⟩ := hΨ
  have hM0 : σ.glob.vars "M" ≠ 0 := by
    have h1 := hI.1.wf.1; have h2 := hI.1.wf.2.1; simp only [Mem.of_R, Mem.of_M] at h1 h2; omega
  refine ⟨(σ.loc "i" + 1) % σ.glob.vars "M", by simp [evalExpr, M, IntBinOp.apply, hM0], ?_⟩
  have ei : upd σ.loc "i" ((σ.loc "i" + 1) % σ.glob.vars "M") "i" =
      (σ.loc "i" + 1) % (Mem.of σ.glob).M := by simp [upd]
  have ek : upd σ.loc "i" ((σ.loc "i" + 1) % σ.glob.vars "M") "k" = σ.loc "k" := by simp [upd]
  simp only [Ψinv]
  rw [ei, ek]
  have hi' := succ_emod hi0 hiM
  refine ⟨⟨Graph.Fine.Inv.scan_index hinv, ?_, ?_, hk0, hkM⟩, hS⟩ <;> rw [hi'] <;> split <;> omega

/-- The test `c = grey` and its branches, C1.1 … C1.5 in the first. -/
theorem step_if :
    Triple F Γ Gm Gc (Asn Ψread)
      (CIF (V "c" ==? .lit grey) (CMD ("k" ::= M) ;;; C1Fine) (CMD ("k" ::= V "k" - 1)))
      (Asn Ψnext) (fun _ => Never) := by
  refine Triple.ite (Asn.stable Ψread_m2) (fun g σ hp =>
    ⟨_, eval_eq rfl rfl, fun hv => ?_, fun hv => ?_⟩)
    (Triple.seq step_kM' (Triple.seq step_c11 (Triple.seq step_c12
      (Triple.seq step_c13 (Triple.seq step_c14 step_c15))))) step_dec
  · obtain ⟨hI, ⟨hinv, hr⟩, -, hg, -⟩ := hp
    exact ⟨hI, Graph.Fine.Inv.read hinv (hg (of_decide_eq_true hv)), hr⟩
  · obtain ⟨hI, hm, hk, -, hS⟩ := hp
    exact ⟨hI, hm, hk, hS (of_decide_eq_false hv)⟩

end Steps

/-- The marking phase: at `k = 0` every node has been examined, and none
    is grey. -/
theorem mark_rg {F : ProcTable} {Γ : RGTable Gh} :
    Triple F Γ Gm Gc Shaded (markingCycle C1Fine) Marked (fun _ => Never) := by
  refine Triple.seq (M := Asn Ψinv) (step_init.pre (Asn.stable Ψsh_m2) fun g σ h =>
    ⟨h.1, h.2.1, h.2.2⟩) ?_
  refine Triple.whileDo (P₁ := Asn Ψbody) (Asn.stable Ψinv_m2) (fun g σ hp =>
    ⟨_, eval_lt rfl rfl, fun hv => ⟨hp.1, hp.2, by simpa using hv⟩, fun hv => ?_⟩)
    (Triple.seq step_read (Triple.seq step_if step_inc))
  obtain ⟨hI, ⟨-, hi0, hiM, hk0, -⟩, hS⟩ := hp
  have hk : σ.loc "k" = 0 := by simp at hv; omega
  rw [hk] at hS
  exact ⟨hI, hS.done hI.1 hi0 hiM⟩

end LHL.Conc.Programs.OnTheFlyGC.FineRG
