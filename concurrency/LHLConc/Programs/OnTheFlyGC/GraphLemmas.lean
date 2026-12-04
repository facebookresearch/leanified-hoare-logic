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
  The graph facts the proofs of the coarse-grained solution (§§4–5) rest
  on, over `Graph.Mem`: what the atomic operations do to the memory, to
  reachability, and to P2 and P3.  Each is a claim of the paper's argument
  made exact; the operations are those of `OnTheFlyGC.lean`'s code.

  - Operations: `setCol`, `shade`, `redirect`, `append` (Note 2).
  - Reachability: colours do not change it; the mutator's redirect makes
    no node reachable, and keeps its source and target reachable;
    appending a garbage node makes exactly that node reachable.
  - §5: shading keeps P2 and P3; C1 on a grey node keeps them; M2 keeps
    them, with the edge it redirects as the new last edge; Corollary 1.
  - Scanning: under P2, no grey node means no white reachable node.
  - `Mem.of` after a store: the operation on the memory.

  Ported from Leanified's `GraphLemmas.lean` (the pure part unchanged; the
  store lemmas restated on the release's states).
-/
import LHLConc.Programs.OnTheFlyGC.Graph

namespace LHL.Conc.Programs.OnTheFlyGC.Graph

open LHL LHL.Conc

attribute [local simp] white grey black

namespace Mem

variable (g : Mem)

/-- Node `j` coloured `c`. -/
def setCol (j c : Int) : Mem := { g with col := upd g.col j c }

/-- Shading node `j`: grey if white, unchanged otherwise. -/
def shade (j : Int) : Mem := if g.col j = white then g.setCol j grey else g

/-- Edge `e` redirected towards `t`. -/
def redirect (e : Edge) (t : Int) : Mem :=
  if e.2 then { g with right := upd g.right e.1 t } else { g with left := upd g.left e.1 t }

/-- Appending node `i` to the free list (Note 2, `OnTheFlyGC.append`): its left edge
to the old head, its right edge to `NIL`, `FREE`'s left edge to it. -/
def append (i : Int) : Mem :=
  ((g.redirect (i, false) (g.left FREE)).redirect (i, true) NIL).redirect (FREE, false) i

/-- No node is white and reachable. -/
def NoWhiteReach : Prop := ∀ j, Reachable g j → g.col j ≠ white

/-- Every root is grey or black. -/
def RootsShaded : Prop := ∀ j, g.root j → g.col j ≠ white

/-- No node is grey (nor anything else: `Mem.of` reads `0`, white, outside the
nodes). -/
def NoGrey : Prop := ∀ j, g.col j ≠ grey

/-! ### The operations, field by field -/

variable {g}

theorem tgt_false {j : Int} : g.tgt (j, false) = g.left j := rfl

theorem tgt_true {j : Int} : g.tgt (j, true) = g.right j := rfl

@[simp] theorem M_setCol {j c : Int} : (g.setCol j c).M = g.M := rfl

@[simp] theorem R_setCol {j c : Int} : (g.setCol j c).R = g.R := rfl

@[simp] theorem tgt_setCol {j c : Int} {e : Edge} : (g.setCol j c).tgt e = g.tgt e := rfl

@[simp] theorem col_setCol {j c x : Int} : (g.setCol j c).col x = if x = j then c else g.col x :=
  rfl

@[simp] theorem M_shade {j : Int} : (g.shade j).M = g.M := by
  unfold shade; split <;> rfl

@[simp] theorem R_shade {j : Int} : (g.shade j).R = g.R := by
  unfold shade; split <;> rfl

@[simp] theorem tgt_shade {j : Int} {e : Edge} : (g.shade j).tgt e = g.tgt e := by
  unfold shade; split <;> rfl

theorem col_shade {j x : Int} :
    (g.shade j).col x = if x = j ∧ g.col j = white then grey else g.col x := by
  unfold shade
  split <;> simp_all

/-- A shaded node is not white. -/
theorem col_shade_self {j : Int} : (g.shade j).col j ≠ white := by
  rw [col_shade]; split <;> simp_all

/-- Shading leaves a node that is not white as it is. -/
theorem col_shade_of_ne_white {j x : Int} (h : g.col x ≠ white) : (g.shade j).col x = g.col x := by
  rw [col_shade]; split <;> simp_all

/-- A node white after shading was white before. -/
theorem white_of_shade {j x : Int} (h : (g.shade j).col x = white) : g.col x = white := by
  rw [col_shade] at h; split at h <;> simp_all

/-- Shading makes no node black. -/
theorem black_of_shade {j x : Int} (h : (g.shade j).col x = black) : g.col x = black := by
  rw [col_shade] at h; split at h <;> simp_all

@[simp] theorem M_redirect {e : Edge} {t : Int} : (g.redirect e t).M = g.M := by
  unfold redirect; split <;> rfl

@[simp] theorem R_redirect {e : Edge} {t : Int} : (g.redirect e t).R = g.R := by
  unfold redirect; split <;> rfl

@[simp] theorem col_redirect {e : Edge} {t : Int} : (g.redirect e t).col = g.col := by
  unfold redirect; split <;> rfl

theorem tgt_redirect {e e' : Edge} {t : Int} :
    (g.redirect e t).tgt e' = if e' = e then t else g.tgt e' := by
  obtain ⟨n, s⟩ := e
  obtain ⟨n', s'⟩ := e'
  cases s <;> cases s' <;> simp [redirect, tgt, upd]

end Mem

/-! ## Reachability -/

/-- Reachability reads only the roots and the edges. -/
theorem Reachable.congr {g g' : Mem} (hR : g'.R = g.R) (ht : ∀ e, g'.tgt e = g.tgt e) {x : Int}
    (h : Reachable g x) : Reachable g' x := by
  induction h with
  | root hj => exact .root (by simpa only [Mem.root, hR] using hj)
  | step b _ ih => rw [← ht]; exact .step b ih

theorem Reachable.node {g : Mem} (hwf : g.WF) {j : Int} (h : Reachable g j) : g.node j := by
  obtain ⟨_, hRM, hsucc⟩ := hwf
  induction h with
  | root hj => simp only [Mem.node, Mem.root] at hj ⊢; omega
  | step b _ ih =>
    cases b
    · exact (hsucc _ ih).1
    · exact (hsucc _ ih).2

theorem reachable_setCol {g : Mem} {j c x : Int} : Reachable (g.setCol j c) x ↔ Reachable g x := by
  exact ⟨Reachable.congr (g := g.setCol j c) (g' := g) rfl (fun _ => rfl),
    Reachable.congr (g := g) (g' := g.setCol j c) rfl (fun _ => rfl)⟩

theorem reachable_shade {g : Mem} {j x : Int} : Reachable (g.shade j) x ↔ Reachable g x := by
  exact ⟨Reachable.congr Mem.R_shade.symm (fun _ => Mem.tgt_shade.symm),
    Reachable.congr Mem.R_shade (fun _ => Mem.tgt_shade)⟩

/-- The mutator's redirect makes no node reachable. -/
theorem Reachable.of_redirect {g : Mem} {e : Edge} {t x : Int} (ht : Reachable g t)
    (h : Reachable (g.redirect e t) x) : Reachable g x := by
  induction h with
  | root hj => exact .root (by simpa only [Mem.root, Mem.R_redirect] using hj)
  | step b _ ih =>
    rw [Mem.tgt_redirect]
    split
    · exact ht
    · exact .step b ih

/-- The source of a redirected edge stays reachable. -/
theorem Reachable.redirect_src {g : Mem} {e : Edge} {t : Int} (hn : Reachable g e.1) :
    Reachable (g.redirect e t) e.1 := by
  suffices ∀ x, Reachable g x → Reachable (g.redirect e t) x ∨ Reachable (g.redirect e t) e.1 from
    (this _ hn).elim id id
  intro x h
  induction h with
  | root hj => exact .inl (.root (by simpa only [Mem.root, Mem.R_redirect] using hj))
  | @step j b _ ih =>
    rcases ih with ih | ih
    · by_cases hb : (j, b) = e
      · subst hb; exact .inr ih
      · have := Reachable.step b ih
        rw [Mem.tgt_redirect, ite_eq_right hb] at this
        exact .inl this
    · exact .inr ih

/-- The target of a redirected edge is reachable, when its source was. -/
theorem Reachable.redirect_tgt {g : Mem} {e : Edge} {t : Int} (hn : Reachable g e.1) :
    Reachable (g.redirect e t) t := by
  have := Reachable.step e.2 (Reachable.redirect_src (t := t) hn)
  rwa [Mem.tgt_redirect, ite_eq_left rfl] at this

/-- The edges after appending node `i`. -/
theorem Mem.tgt_append {g : Mem} {i : Int} {e : Edge} :
    (g.append i).tgt e =
      if e = (FREE, false) then i else if e = (i, true) then NIL
      else if e = (i, false) then g.left FREE else g.tgt e := by
  simp only [Mem.append, Mem.tgt_redirect]

/-- Appending a garbage node makes it, and nothing else, reachable. -/
theorem reachable_append {g : Mem} (hwf : g.WF) {i x : Int} (hi : g.node i) (hg : ¬ Reachable g i) :
    Reachable (g.append i) x ↔ Reachable g x ∨ x = i := by
  have hR : 2 ≤ g.R := hwf.1
  have hfree : Reachable g FREE := .root ⟨by decide, by simp only [FREE]; omega⟩
  have hnil : Reachable g NIL := .root ⟨by decide, by simp only [NIL]; omega⟩
  have hiF : i ≠ FREE := fun h => hg (h ▸ hfree)
  have hrA : (g.append i).R = g.R := by simp [Mem.append]
  have hiA : Reachable (g.append i) i := by
    have := Reachable.step false
      (Reachable.root (g := g.append i) (j := FREE) ⟨by decide, by simp only [FREE, hrA]; omega⟩)
    rw [Mem.tgt_append, ite_eq_left rfl] at this
    exact this
  constructor
  · intro h
    induction h with
    | root hj => exact .inl (.root (by simpa only [Mem.root, hrA] using hj))
    | @step j b _ ih =>
      rw [Mem.tgt_append]
      split
      · exact .inr rfl
      split
      · exact .inl hnil
      split
      · exact .inl (Reachable.step false hfree)
      rcases ih with ih | rfl
      · exact .inl (.step b ih)
      · cases b <;> simp_all
  · rintro (h | rfl)
    · induction h with
      | root hj => exact .root (by simpa only [Mem.root, hrA] using hj)
      | @step j b hj ih =>
        have hji : j ≠ i := fun h => hg (h ▸ hj)
        by_cases hF : (j, b) = (FREE, false)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hF
          have := Reachable.step false hiA
          rw [Mem.tgt_append] at this
          simp [hiF] at this
          exact this
        · have := Reachable.step b ih
          rw [Mem.tgt_append, ite_eq_right hF] at this
          simpa [hji] using this
    · exact hiA

/-! ## Well-formedness -/

theorem WF.setCol {g : Mem} (h : g.WF) {j c : Int} : (g.setCol j c).WF := by
  exact h

theorem WF.shade {g : Mem} (h : g.WF) {j : Int} : (g.shade j).WF := by
  unfold Mem.shade; split
  · exact WF.setCol h
  · exact h

theorem WF.redirect {g : Mem} (h : g.WF) {e : Edge} {t : Int} (ht : g.node t) :
    (g.redirect e t).WF := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Mem.redirect
  split
  · refine ⟨h1, h2, fun j hj => ⟨(h3 j hj).1, ?_⟩⟩
    simp only [upd]; split
    · exact ht
    · exact (h3 j hj).2
  · refine ⟨h1, h2, fun j hj => ⟨?_, (h3 j hj).2⟩⟩
    simp only [upd]; split
    · exact ht
    · exact (h3 j hj).1

theorem WF.append {g : Mem} (h : g.WF) {i : Int} (hi : g.node i) : (g.append i).WF := by
  have hF : g.node FREE := ⟨by decide, by have := h.1; have := h.2.1; simp only [FREE]; omega⟩
  have hN : g.node NIL := ⟨by decide, by have := h.1; have := h.2.1; simp only [NIL]; omega⟩
  exact WF.redirect (WF.redirect (WF.redirect h (h.2.2 _ hF).1) (by simpa [Mem.node] using hN))
    (by simpa [Mem.node] using hi)

/-! ## P2 and P3 (§5) -/

/-- The target of a propagation path is white. -/
theorem PropTo.col_eq_white {g : Mem} {C : Edge → Prop} {y : Int} (h : PropTo g C y) :
    g.col y = white := by
  cases h with
  | first _ _ _ hw => exact hw
  | next _ _ _ hw => exact hw

/-- A propagation path to `y` in `g`, `y` white in `g'`, gives one in `g'` when: each edge of
it whose target is still white keeps that target and avoids `C'`; the grey node starting it stays
grey (when its edge's target is still white); and a node of it turned from white is grey. A node
of the path that has been shaded starts the rest of the path. -/
theorem PropTo.transfer {g g' : Mem} {C C' : Edge → Prop} {y : Int} (h : PropTo g C y)
    (hy : g'.col y = white)
    (hedge : ∀ n b, g.col n ≠ black → ¬ C (n, b) → g.col (g.tgt (n, b)) = white →
      g'.col (g.tgt (n, b)) = white → g'.tgt (n, b) = g.tgt (n, b) ∧ ¬ C' (n, b))
    (hgrey : ∀ n b, g.col n = grey → ¬ C (n, b) → g.col (g.tgt (n, b)) = white →
      g'.col (g.tgt (n, b)) = white → g'.col n = grey)
    (hwhite : ∀ n, g.col n = white → g'.col n ≠ white → g'.col n = grey) :
    PropTo g' C' y := by
  induction h with
  | @first n b hg hC hw =>
    obtain ⟨ht, hC'⟩ := hedge n b (by rw [hg]; decide) hC hw hy
    have hgr := hgrey n b hg hC hw hy
    rw [← ht] at hy ⊢
    exact .first b hgr hC' hy
  | @next n b hp hC hw ih =>
    obtain ⟨ht, hC'⟩ := hedge n b (by rw [hp.col_eq_white]; decide) hC hw hy
    rw [← ht] at hy ⊢
    by_cases hn : g'.col n = white
    · exact .next b (ih hn) hC' hy
    · exact .first b (hwhite n hp.col_eq_white hn) hC' hy

/-- Shading keeps a propagation path to a node that stays white (it may get
shorter). -/
theorem PropTo.shade {g : Mem} {C : Edge → Prop} {j y : Int} (h : PropTo g C y)
    (hy : (g.shade j).col y = white) : PropTo (g.shade j) C y := by
  refine h.transfer hy (fun _ _ _ hC _ _ => ⟨Mem.tgt_shade, hC⟩) ?_ ?_
  · intro n _ hg _ _ _
    rw [Mem.col_shade]; split <;> simp_all
  · intro n hw hn
    rw [Mem.col_shade] at hn ⊢; split <;> simp_all

theorem P2.shade {g : Mem} (h : P2 g) (j : Int) : P2 (g.shade j) := by
  intro y hy hw
  exact (h y (reachable_shade.1 hy) (Mem.white_of_shade hw)).shade hw

theorem P3.shade {g : Mem} {last : Edge} (h : P3 g last) (j : Int) : P3 (g.shade j) last := by
  rintro e ⟨hn, hb, hw⟩
  rw [Mem.tgt_shade] at hw
  exact h e ⟨by simpa [Mem.node] using hn, Mem.black_of_shade hb, Mem.white_of_shade hw⟩

/-- §5's C1 on a grey node `i`: shade its successors, then make it black. -/
def Mem.C1 (g : Mem) (i : Int) : Mem :=
  ((g.shade (g.left i)).shade (g.right i)).setCol i black

/-- After C1's shadings, node `i` is still grey and its successors are not white. -/
theorem C1_shaded {g : Mem} {i : Int} (hi : g.col i = grey) :
    ((g.shade (g.left i)).shade (g.right i)).col i = grey ∧
    ∀ b, ((g.shade (g.left i)).shade (g.right i)).col (g.tgt (i, b)) ≠ white := by
  have hiw : g.col i ≠ white := by rw [hi]; decide
  refine ⟨?_, fun b => ?_⟩
  · rw [Mem.col_shade_of_ne_white, Mem.col_shade_of_ne_white hiw, hi]
    rwa [Mem.col_shade_of_ne_white hiw]
  · cases b
    · simp only [Mem.tgt_false]
      by_cases h : (g.shade (g.left i)).col (g.left i) = white
      · exact absurd h Mem.col_shade_self
      · rw [Mem.col_shade_of_ne_white h]; exact h
    · exact Mem.col_shade_self

theorem P2.C1 {g : Mem} (h : P2 g) {i : Int} (hi : g.col i = grey) : P2 (g.C1 i) := by
  obtain ⟨hi₂, hsucc⟩ := C1_shaded hi
  have h₂ := (h.shade (g.left i)).shade (g.right i)
  intro y hy hw
  have hyi : y ≠ i := by rintro rfl; simp [Mem.C1] at hw
  have hw₂ : ((g.shade (g.left i)).shade (g.right i)).col y = white := by
    simpa [Mem.C1, hyi] using hw
  refine (h₂ y (reachable_setCol.1 hy) hw₂).transfer hw
    (fun _ _ _ hC _ _ => ⟨rfl, hC⟩) ?_ ?_
  · intro n b hg _ hwt _
    have hni : n ≠ i := by
      rintro rfl
      exact hsucc b (by simpa using hwt)
    simpa [Mem.C1, hni] using hg
  · intro n hn hn'
    have hni : n ≠ i := by rintro rfl; simp_all
    simp_all [Mem.C1]

theorem P3.C1 {g : Mem} {last : Edge} (h : P3 g last) {i : Int} (hi : g.col i = grey) :
    P3 (g.C1 i) last := by
  obtain ⟨hi₂, hsucc⟩ := C1_shaded hi
  have h₂ := (h.shade (g.left i)).shade (g.right i)
  rintro ⟨n, b⟩ ⟨hn, hb, hw⟩
  simp only [Mem.C1, Mem.tgt_setCol, Mem.col_setCol, Mem.tgt_shade] at hb hw
  by_cases hni : n = i
  · subst hni
    split at hw
    · simp_all
    · exact absurd hw (hsucc b)
  · rw [ite_eq_right hni] at hb
    split at hw
    · simp_all
    · exact h₂ _ ⟨by simpa [Mem.node, Mem.C1] using hn, hb, by simpa using hw⟩

theorem ColOk.shade {g : Mem} (h : g.ColOk) (j : Int) : (g.shade j).ColOk := by
  intro x hx
  rw [Mem.col_shade]; split
  · simp
  · exact h x (by simpa [Mem.node] using hx)

theorem ColOk.redirect {g : Mem} (h : g.ColOk) (e : Edge) (t : Int) : (g.redirect e t).ColOk := by
  intro x hx
  rw [Mem.col_redirect]
  exact h x (by simpa [Mem.node] using hx)

theorem RootsShaded.shade {g : Mem} (h : g.RootsShaded) (j : Int) : (g.shade j).RootsShaded := by
  intro x hx
  rw [Mem.col_shade]; split
  · simp
  · exact h x (by simpa [Mem.root] using hx)

theorem RootsShaded.redirect {g : Mem} (h : g.RootsShaded) (e : Edge) (t : Int) :
    (g.redirect e t).RootsShaded := by
  intro x hx
  rw [Mem.col_redirect]
  exact h x (by simpa [Mem.root] using hx)

/-- Corollary 1: with every root grey or black, P1 gives P2. -/
theorem P2.of_P1 {g : Mem} (hwf : g.WF) (hc : g.ColOk) (hr : g.RootsShaded) (h : P1 g) : P2 g := by
  intro y hy
  induction hy with
  | root hj => intro hw; exact absurd hw (hr _ hj)
  | @step j b hj ih =>
    intro hw
    by_cases hjw : g.col j = white
    · exact .next b (ih hjw) not_false hw
    · rcases hc j (hj.node hwf) with h' | h' | h'
      · exact absurd h' hjw
      · exact .first b h' not_false hw
      · exact absurd ⟨hj.node hwf, h', hw⟩ (h (j, b))

/-- §5's M2 with a redirect: shade the target of the last edge, then redirect
edge `e`, between reachable nodes, towards `t`; `e` is the new last edge. -/
theorem P2_P3.M2 {g : Mem} (hwf : g.WF) (hc : g.ColOk) {last e : Edge} {t : Int} (hr : g.RootsShaded)
    (h2 : P2 g) (h3 : P3 g last) (hn : Reachable g e.1) (ht : Reachable g t) :
    P2 ((g.shade (g.tgt last)).redirect e t) ∧ P3 ((g.shade (g.tgt last)).redirect e t) e := by
  have hw₁ : (g.shade (g.tgt last)).col (g.tgt last) ≠ white := Mem.col_shade_self
  have hbw : P3 ((g.shade (g.tgt last)).redirect e t) e := by
    rintro e' ⟨hn', hb', hw'⟩
    refine Classical.byContradiction fun hne => ?_
    rw [Mem.tgt_redirect, ite_eq_right hne, Mem.col_redirect, Mem.tgt_shade] at hw'
    rw [Mem.col_redirect] at hb'
    obtain rfl := h3 e' ⟨by simpa [Mem.node] using hn', Mem.black_of_shade hb',
      Mem.white_of_shade hw'⟩
    exact hw₁ hw'
  refine ⟨?_, hbw⟩
  by_cases hb : (g.shade (g.tgt last)).col e.1 = black
  · intro y hy hw
    have hy₁ := (reachable_shade (j := g.tgt last)).2 ht |>.of_redirect hy
    rw [Mem.col_redirect] at hw
    refine ((h2.shade _) y hy₁ hw).transfer (by rwa [Mem.col_redirect]) ?_ ?_ ?_
    · intro n b hnb hC _ _
      refine ⟨?_, hC⟩
      rw [Mem.tgt_redirect, ite_eq_right]
      rintro rfl
      exact hnb hb
    · intro n _ hg _ _ _
      rwa [Mem.col_redirect]
    · intro n hn hn'
      rw [Mem.col_redirect] at hn' ⊢
      exact absurd hn hn'
  · refine P2.of_P1 (WF.redirect (WF.shade hwf) ?_) (ColOk.redirect (ColOk.shade hc _) _ _)
      (RootsShaded.redirect (RootsShaded.shade hr _) _ _) ?_
    · simpa [Mem.node] using ht.node hwf
    · intro e' hbw'
      obtain rfl := hbw e' hbw'
      exact hb (by simpa using hbw'.2.1)

/-! ## Scanning -/

/-- A propagation path starts at a grey node. -/
theorem PropTo.exists_grey {g : Mem} {C : Edge → Prop} {y : Int} (h : PropTo g C y) :
    ∃ n, g.col n = grey := by
  induction h with
  | first _ hg _ _ => exact ⟨_, hg⟩
  | next _ _ _ _ ih => exact ih

/-- Under P2, the absence of grey nodes means no white node is reachable: the
marking phase's target state (§4). -/
theorem NoWhiteReach.of_P2 {g : Mem} (h : P2 g) (hg : g.NoGrey) : g.NoWhiteReach := by
  intro j hj hw
  obtain ⟨n, hn⟩ := (h j hj hw).exists_grey
  exact hg n hn

/-! ## The memory after a store -/

theorem cellN_set {γ : GlobalState} {a : GAVar} {k v j : Int} (hk : 0 ≤ k)
    (hlen : k.toNat < (γ.arrs a).length) :
    cellN { γ with arrs := upd γ.arrs a ((γ.arrs a).set k.toNat v) } a j =
      if j = k then v else cellN γ a j := by
  unfold cellN
  simp only [upd, ite_true]
  by_cases hj : 0 ≤ j
  · simp only [hj, ite_true, List.getElem?_set]
    by_cases hjk : j = k
    · subst hjk; simp [hlen]
    · have : ¬ k.toNat = j.toNat := by omega
      simp [this, hjk]
  · have : j ≠ k := by omega
    simp [hj, this]

theorem cellN_other {γ : GlobalState} {a b : GAVar} {l : List Int} {j : Int} (h : b ≠ a) :
    cellN { γ with arrs := upd γ.arrs a l } b j = cellN γ b j := by
  simp [cellN, upd, h]

theorem of_store_col {σ : State} {k v : Int} (hk : 0 ≤ k)
    (hlen : k.toNat < (σ.glob.arrs "col").length) :
    Mem.of (σ.updArr "col" ((σ.glob.arrs "col").set k.toNat v)).glob = (Mem.of σ.glob).setCol k v := by
  simp only [Mem.of, Mem.setCol, State.updArr, Mem.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> funext j
  · exact cellN_other (by decide)
  · exact cellN_other (by decide)
  · rw [cellN_set hk hlen]; rfl

theorem of_store_left {σ : State} {k v : Int} (hk : 0 ≤ k)
    (hlen : k.toNat < (σ.glob.arrs "left").length) :
    Mem.of (σ.updArr "left" ((σ.glob.arrs "left").set k.toNat v)).glob =
      (Mem.of σ.glob).redirect (k, false) v := by
  simp only [Mem.of, Mem.redirect, State.updArr, Bool.false_eq_true, ite_false, Mem.mk.injEq,
    true_and]
  refine ⟨?_, ?_, ?_⟩ <;> funext j
  · rw [cellN_set hk hlen]; rfl
  · exact cellN_other (by decide)
  · exact cellN_other (by decide)

theorem of_store_right {σ : State} {k v : Int} (hk : 0 ≤ k)
    (hlen : k.toNat < (σ.glob.arrs "right").length) :
    Mem.of (σ.updArr "right" ((σ.glob.arrs "right").set k.toNat v)).glob =
      (Mem.of σ.glob).redirect (k, true) v := by
  simp only [Mem.of, Mem.redirect, State.updArr, ite_true, Mem.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> funext j
  · exact cellN_other (by decide)
  · rw [cellN_set hk hlen]; rfl
  · exact cellN_other (by decide)

/-- A store into an array the collector's memory does not read. -/
theorem of_store_other {γ : GlobalState} {a : GAVar} {l : List Int}
    (hl : a ≠ "left") (hr : a ≠ "right") (hc : a ≠ "col") :
    Mem.of { γ with arrs := upd γ.arrs a l } = Mem.of γ := by
  simp only [Mem.of, Mem.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> funext j
  · exact cellN_other (Ne.symm hl)
  · exact cellN_other (Ne.symm hr)
  · exact cellN_other (Ne.symm hc)

end LHL.Conc.Programs.OnTheFlyGC.Graph
