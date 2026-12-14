import LHLConc.Scope.RG
import LHLConc.Bench.OnTheFlyGC

set_option maxHeartbeats 4000000

namespace LHL.Task
open LHL

-- !task @start
/-
  Reference (conc-rg): the rely-guarantee safety proof of
  `concurrency/LHLConc/Programs/OnTheFlyGC/FineRG.lean` and the files it imports
  outside the arm's scope, inlined, namespaces under `LHL.Task`; the final
  theorem gives `FineRG.gcFine_holds`'s premises of `Triple.cholds`.
-/
open LHL.Conc.Programs LHL.Conc.Programs.OnTheFlyGC

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/Graph.lean` -/

namespace OnTheFlyGC.Graph

open LHL LHL.Conc

/-- An edge: its source and side (`false` left, `true` right). -/
abbrev Edge := Int × Bool

/-- The memory as the collector's proof sees it. -/
structure Mem where
  M : Int
  R : Int
  left : Int → Int
  right : Int → Int
  col : Int → Int

/-- Cell `j` of array `a`: `0` at a negative index and past the end. -/
def cellN (γ : GlobalState) (a : GAVar) (j : Int) : Int :=
  if 0 ≤ j then (γ.arrs a)[j.toNat]?.getD 0 else 0

/-- The memory of a shared state. -/
def Mem.of (γ : GlobalState) : Mem :=
  ⟨γ.vars "M", γ.vars "R", cellN γ "left", cellN γ "right", cellN γ "col"⟩

namespace Mem

variable (g : Mem)

/-- The target of an edge. -/
def tgt (e : Edge) : Int := if e.2 then g.right e.1 else g.left e.1

/-- `j` is a node. -/
def node (j : Int) : Prop := 0 ≤ j ∧ j < g.M

/-- `j` is a root. -/
def root (j : Int) : Prop := 0 ≤ j ∧ j < g.R

/-- `2 ≤ R ≤ M`, and every edge of a node leads to a node. -/
def WF : Prop := 2 ≤ g.R ∧ g.R ≤ g.M ∧ ∀ j, g.node j → g.node (g.left j) ∧ g.node (g.right j)

/-- Every node is white, grey or black. -/
def ColOk : Prop := ∀ j, g.node j → g.col j = white ∨ g.col j = grey ∨ g.col j = black

end Mem

/-- `j` is reachable from a root along edges. -/
inductive Reachable (g : Mem) : Int → Prop
  | root {j : Int} : g.root j → Reachable g j
  | step {j : Int} (b : Bool) : Reachable g j → Reachable g (g.tgt (j, b))

/-- A propagation path avoiding the edges in `C` leads to `j` (§5): a path
    starting from a grey node, all of whose edges have white targets. -/
inductive PropTo (g : Mem) (C : Edge → Prop) : Int → Prop
  | first {n : Int} (b : Bool) : g.col n = grey → ¬ C (n, b) → g.col (g.tgt (n, b)) = white →
      PropTo g C (g.tgt (n, b))
  | next {n : Int} (b : Bool) : PropTo g C n → ¬ C (n, b) → g.col (g.tgt (n, b)) = white →
      PropTo g C (g.tgt (n, b))

/-- `e` leads from a black node to a white one. -/
def BW (g : Mem) (e : Edge) : Prop := g.node e.1 ∧ g.col e.1 = black ∧ g.col (g.tgt e) = white

/-- P1: no edge leads from a black node to a white one. -/
def P1 (g : Mem) : Prop := ∀ e, ¬ BW g e

/-- P2: a propagation path leads to every white reachable node. -/
def P2 (g : Mem) : Prop := ∀ j, Reachable g j → g.col j = white → PropTo g (fun _ => False) j

/-- P3: only the last edge placed by the mutator, `last`, may lead from a
    black node to a white one. -/
def P3 (g : Mem) (last : Edge) : Prop := ∀ e, BW g e → e = last

end OnTheFlyGC.Graph

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/GraphLemmas.lean` -/

namespace OnTheFlyGC.Graph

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

end OnTheFlyGC.Graph

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/ReachGraph.lean` -/

namespace OnTheFlyGC.ReachGraph

open Graph (Mem Reachable)

/-- A path of at most `r` edges leads from a root to `j`. -/
def ReachIn (g : Mem) : Nat → Int → Prop
  | 0, j => g.root j
  | r + 1, j => ReachIn g r j ∨ ∃ i b, ReachIn g r i ∧ j = g.tgt (i, b)

variable {g : Mem}

theorem ReachIn.root {r : Nat} {j : Int} (h : g.root j) : ReachIn g r j := by
  induction r with
  | zero => exact h
  | succ r ih => exact Or.inl ih

theorem ReachIn.mono {r s : Nat} (hrs : r ≤ s) {j : Int} (h : ReachIn g r j) : ReachIn g s j := by
  induction hrs with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem ReachIn.reachable {r : Nat} {j : Int} (h : ReachIn g r j) : Reachable g j := by
  induction r generalizing j with
  | zero => exact .root h
  | succ r ih =>
    rcases h with h | ⟨i, b, hi, rfl⟩
    · exact ih h
    · exact .step b (ih hi)

theorem reachable_node (hwf : g.WF) {j : Int} (h : Reachable g j) : g.node j := by
  induction h with
  | root hr => exact ⟨hr.1, by have := hwf.2.1; have := hr.2; omega⟩
  | step b _ ih =>
    have := hwf.2.2 _ ih
    cases b
    · exact this.1
    · exact this.2

theorem reachIn_of_reachable_exists {j : Int} (h : Reachable g j) : ∃ r, ReachIn g r j := by
  induction h with
  | root hr => exact ⟨0, hr⟩
  | step b _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r + 1, Or.inr ⟨_, b, hr, rfl⟩⟩

/-- Once a round adds nothing, no later round does. -/
theorem ReachIn.stable {r : Nat} (hs : ∀ k, ReachIn g (r + 1) k → ReachIn g r k) :
    ∀ m k, ReachIn g (r + m) k → ReachIn g r k := by
  intro m
  induction m with
  | zero => intro k h; exact h
  | succ m ih =>
    intro k h
    rcases h with h | ⟨i, b, hi, rfl⟩
    · exact ih k h
    · exact hs _ (Or.inr ⟨i, b, ih i hi, rfl⟩)

theorem countP_lt {α : Type} {l : List α} {p q : α → Bool} (hpq : ∀ x ∈ l, p x → q x)
    (h : ∃ x ∈ l, q x ∧ ¬ p x) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    have hle : l.countP p ≤ l.countP q :=
      List.countP_mono_left (fun x hx => hpq x (List.mem_cons_of_mem a hx))
    have hpa := hpq a List.mem_cons_self
    obtain ⟨x, hx, hqx, hpx⟩ := h
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [Bool.not_eq_true] at hpx
      simp only [hqx, hpx, Bool.false_eq_true, ↓reduceIte]
      omega
    · have := ih (fun y hy => hpq y (List.mem_cons_of_mem a hy)) ⟨x, hx, hqx, hpx⟩
      cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

open Classical in
/-- How many of the nodes `0 … n-1` a path of at most `r` edges reaches. -/
noncomputable def count (g : Mem) (n r : Nat) : Nat :=
  (List.range n).countP fun (k : Nat) => decide (ReachIn g r (k : Int))

theorem count_lt (hwf : g.WF) {n r : Nat} (hn : g.M = n)
    (hs : ¬ ∀ k, ReachIn g (r + 1) k → ReachIn g r k) : count g n r < count g n (r + 1) := by
  apply countP_lt
  · intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    exact Or.inl hx
  · simp only [Classical.not_forall] at hs
    obtain ⟨k, hk, hk'⟩ := hs
    have hnode := reachable_node hwf hk.reachable
    refine ⟨k.toNat, ?_, ?_, ?_⟩
    · simp only [List.mem_range]; have := hnode.1; have := hnode.2; have := hn; omega
    · simp only [decide_eq_true_eq]
      rwa [Int.toNat_of_nonneg hnode.1]
    · simp only [decide_eq_true_eq]
      rwa [Int.toNat_of_nonneg hnode.1]

/-- Some round within the first `M + 1` adds nothing. -/
theorem exists_stable (hwf : g.WF) {n : Nat} (hn : g.M = n) :
    ∃ r ≤ n, ∀ k, ReachIn g (r + 1) k → ReachIn g r k := by
  refine Classical.byContradiction fun hne => ?_
  have hgrow : ∀ r ≤ n + 1, r ≤ count g n r := by
    intro r
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have := count_lt hwf hn (fun hs => hne ⟨r, by omega, hs⟩)
      have := ih (by omega)
      omega
  have h1 := hgrow (n + 1) (Nat.le_refl _)
  have h2 : count g n (n + 1) ≤ n := by
    unfold count
    exact Nat.le_trans List.countP_le_length (by simp)
  omega

/-- In a well-formed memory, a path of at most `M` edges leads to every
reachable node. -/
theorem reachIn_of_reachable (hwf : g.WF) {j : Int} (h : Reachable g j) :
    ReachIn g g.M.toNat j := by
  obtain ⟨r₀, hr₀, hs⟩ := exists_stable hwf (n := g.M.toNat)
    (by have := hwf.2.1; have := hwf.1; omega)
  obtain ⟨r, hr⟩ := reachIn_of_reachable_exists h
  by_cases hle : r ≤ r₀
  · exact (hr.mono hle).mono hr₀
  · have := ReachIn.stable hs (r - r₀) j (by rwa [Nat.add_sub_cancel' (by omega)])
    exact this.mono hr₀

end OnTheFlyGC.ReachGraph

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/ReachCode.lean` -/

namespace OnTheFlyGC.ReachCode

open LHL LHL.Conc LHL.WP
open Graph (Mem Reachable cellN)
open ReachGraph (ReachIn)

open Classical in
/-- The marks `reachCode` leaves: `1` on the reachable nodes, `0` elsewhere. -/
noncomputable def reachMarks (γ : GlobalState) : List Int :=
  List.ofFn (n := (γ.vars "M").toNat) fun j => if Reachable (Mem.of γ) j then 1 else 0

/-- The shared state `reachCode a` ends in: the marks in `a`. -/
noncomputable def reachGlob (a : GAVar) (γ : GlobalState) : GlobalState :=
  { γ with arrs := upd γ.arrs a (reachMarks γ) }

/-- Cell `k` of `a` in `τ`, the release's normal form. -/
abbrev mk (a : GAVar) (τ : State) (k : Int) : Int := (τ.glob.arrs a)[k.toNat]?.getD 0

/-- What `reachCode a` keeps of the state `σ` it starts in. -/
def RF (a : GAVar) (σ τ : State) : Prop :=
  τ.glob.vars = σ.glob.vars ∧ (∀ b, b ≠ a → τ.glob.arrs b = σ.glob.arrs b) ∧
    (τ.glob.arrs a).length = (σ.glob.vars "M").toNat ∧
    ∀ y : Var, y ≠ "rj" → y ≠ "rr" → τ.loc y = σ.loc y

/-! ## Small facts -/

@[simp] theorem loc_updArr {τ : State} {b : GAVar} {l : List Int} : (τ.updArr b l).loc = τ.loc :=
  rfl

@[simp] theorem glob_updLocal {τ : State} {x : Var} {v : Int} : (τ.updLocal x v).glob = τ.glob :=
  rfl

@[simp] theorem loc_updLocal {τ : State} {x : Var} {v : Int} :
    (τ.updLocal x v).loc = upd τ.loc x v := rfl

theorem getD_set {l : List Int} {j k v : Int} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hjl : j.toNat < l.length) :
    (l.set j.toNat v)[k.toNat]?.getD 0 = if k = j then v else l[k.toNat]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : k = j
  · subst h; simp [hjl]
  · have : ¬ j.toNat = k.toNat := by omega
    simp [this, h]

theorem RF.lassign {a : GAVar} {σ τ : State} {x : Var} {v : Int} (h : RF a σ τ)
    (hx : x = "rj" ∨ x = "rr") : RF a σ (τ.updLocal x v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun y hj hr => ?_⟩
  have hyx : y ≠ x := by rcases hx with rfl | rfl <;> assumption
  simp [State.updLocal, upd, hyx, h4 y hj hr]

theorem RF.store {a : GAVar} {σ τ : State} {j v : Int} (h : RF a σ τ) :
    RF a σ (τ.updArr a ((τ.glob.arrs a).set j.toNat v)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun b hb => ?_, ?_, h4⟩
  · simp [State.updArr, upd, hb, h2 b hb]
  · simp [State.updArr, upd, h3]

theorem RF.M {a : GAVar} {σ τ : State} (h : RF a σ τ) : τ.glob.vars "M" = σ.glob.vars "M" := by
  rw [h.1]

theorem mk_store {a : GAVar} {τ : State} {j v k : Int} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hjl : j.toNat < (τ.glob.arrs a).length) :
    mk a (τ.updArr a ((τ.glob.arrs a).set j.toNat v)) k = if k = j then v else mk a τ k := by
  simp only [mk, State.updArr, upd, ite_true]
  exact getD_set hj hk hjl

theorem mk_updLocal {a : GAVar} {τ : State} {x : Var} {v k : Int} :
    mk a (τ.updLocal x v) k = mk a τ k := rfl

theorem eval_lt_rj {τ : State} {e : Expr} {B : Int} (he : evalExpr e τ = .ok B) :
    evalBExpr (V "rj" <? e) τ = .ok (decide (τ.loc "rj" < B)) := by
  simp [evalBExpr, evalExpr, he, IntCmpOp.apply]

theorem eval_lt_rr {τ : State} {e : Expr} {B : Int} (he : evalExpr e τ = .ok B) :
    evalBExpr (V "rr" <? e) τ = .ok (decide (τ.loc "rr" < B)) := by
  simp [evalBExpr, evalExpr, he, IntCmpOp.apply]

theorem eval_incr {τ : State} {x : Var} :
    evalExpr (V x + 1) τ = .ok (τ.loc x + 1) := rfl

/-- A successor array, read at a node, in a state `reachCode a` reached. -/
theorem eval_succ {a : GAVar} {σ τ : State} (h : RF a σ τ) {b : GAVar} (hba : b ≠ a)
    (hlen : (σ.glob.arrs b).length = (σ.glob.vars "M").toNat) {j : Int} (hj : 0 ≤ j)
    (hjM : j < σ.glob.vars "M") {e : Expr} (he : evalExpr e τ = .ok j) :
    evalExpr (A b e) τ = .ok (cellN σ.glob b j) := by
  rw [LHL.Lib.evalExpr_aread_of_lt he hj (by rw [h.2.1 b hba]; omega), h.2.1 b hba]
  simp [cellN, hj]

/-! ## The fill loops -/

/-- `while rj < bnd do (a[rj] := val; rj := rj + 1)` from `rj = 0`, `bnd`
    evaluating to `B ≤ M`: `val` in cells `0 … B-1`, the rest as before. -/
theorem fill_wp {F : ProcTable} {Γ : Contracts} {a : GAVar} {σ τ₀ : State} {bnd val : Expr}
    {B v : Int} (f : Int → Int) (hB : 0 ≤ B) (hBM : B ≤ σ.glob.vars "M")
    (hbnd : ∀ τ, RF a σ τ → evalExpr bnd τ = .ok B) (hval : ∀ τ, evalExpr val τ = .ok v)
    (h₀ : RF a σ τ₀) (hj₀ : τ₀.loc "rj" = 0)
    (hf : ∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = f k) :
    WpD F Γ (WHILE (V "rj" <? bnd) (a⟦V "rj"⟧ ::= val ;; "rj" ::= V "rj" + 1))
      (okOnly fun τ => RF a σ τ ∧ ∀ k, 0 ≤ k → k < σ.glob.vars "M" →
        mk a τ k = if k < B then v else f k) τ₀ := by
  refine WpD.whileDo (fun τ => RF a σ τ ∧ 0 ≤ τ.loc "rj" ∧ τ.loc "rj" ≤ B ∧
      ∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ k = if k < τ.loc "rj" then v else f k)
    ⟨h₀, by omega, by omega, fun k hk hkM => by rw [hf k hk hkM, hj₀, ite_eq_right (by omega)]⟩
    (fun τ ⟨hr, _⟩ => ⟨_, eval_lt_rj (hbnd τ hr)⟩) (fun τ ⟨hr, hj0, hjB, hc⟩ hg => ?_)
    (fun τ ⟨hr, hj0, hjB, hc⟩ hg => ?_)
  · rw [eval_lt_rj (hbnd τ hr)] at hg
    have hjB' : τ.loc "rj" < B := by simpa using hg
    have hjl : (τ.loc "rj").toNat < (τ.glob.arrs a).length := by rw [hr.2.2.1]; omega
    rw [onOk_okOnly]
    refine WpD.seq_ok (.store rfl (hval τ) hj0 hjl rfl) fun τ₁ h₁ => ?_
    subst h₁
    refine .lassign eval_incr ?_
    refine ⟨hr.store.lassign (.inl rfl), ?_, ?_, fun k hk hkM => ?_⟩
    · simp [upd]; omega
    · simp [upd]; omega
    · simp only [mk_updLocal]
      rw [mk_store hj0 hk hjl, hc k hk hkM]
      simp only [loc_updLocal, loc_updArr, upd, ite_true]
      by_cases hkj : k = τ.loc "rj"
      · simp [hkj]; omega
      · by_cases hlt : k < τ.loc "rj"
        · simp [hkj, hlt, show k < τ.loc "rj" + 1 by omega]
        · simp [hkj, hlt, show ¬ k < τ.loc "rj" + 1 by omega]
  · rw [eval_lt_rj (hbnd τ hr)] at hg
    have hjB' : τ.loc "rj" = B := by simp at hg; omega
    exact ⟨hr, fun k hk hkM => by rw [hc k hk hkM, hjB']⟩

/-! ## The marking rounds -/

/-- The marks between steps of the rounds: each `0` or `1`, and only
    reachable nodes marked. -/
def MarkInv (a : GAVar) (σ τ : State) : Prop :=
  ∀ k, 0 ≤ k → k < σ.glob.vars "M" →
    (mk a τ k = 0 ∨ mk a τ k = 1) ∧ (mk a τ k = 1 → Reachable (Mem.of σ.glob) k)

theorem MarkInv.set_one {a : GAVar} {σ τ : State} (h : MarkInv a σ τ) (hr : RF a σ τ) {p : Int}
    (hp : 0 ≤ p) (hpM : p < σ.glob.vars "M") (hreach : Reachable (Mem.of σ.glob) p) :
    MarkInv a σ (τ.updArr a ((τ.glob.arrs a).set p.toNat 1)) := by
  have hpl : p.toNat < (τ.glob.arrs a).length := by rw [hr.2.2.1]; omega
  intro k hk hkM
  rw [mk_store hp hk hpl]
  by_cases hkp : k = p
  · subst hkp; simp [hreach]
  · simp only [hkp, ite_false]; exact h k hk hkM

theorem mk_store_one {a : GAVar} {τ : State} {p k : Int} (hp : 0 ≤ p) (hk : 0 ≤ k)
    (hpl : p.toNat < (τ.glob.arrs a).length) :
    mk a (τ.updArr a ((τ.glob.arrs a).set p.toNat 1)) k = 1 ↔ k = p ∨ mk a τ k = 1 := by
  rw [mk_store hp hk hpl]
  by_cases h : k = p <;> simp [h]

theorem succ_facts {σ : State} (hwf : (Mem.of σ.glob).WF) {j : Int} (hj : 0 ≤ j)
    (hjM : j < σ.glob.vars "M") :
    (0 ≤ cellN σ.glob "left" j ∧ cellN σ.glob "left" j < σ.glob.vars "M") ∧
      (0 ≤ cellN σ.glob "right" j ∧ cellN σ.glob "right" j < σ.glob.vars "M") :=
  hwf.2.2 j ⟨hj, hjM⟩

theorem reach_succ {σ : State} {j : Int} (b : Bool) (h : Reachable (Mem.of σ.glob) j) :
    Reachable (Mem.of σ.glob) (if b then cellN σ.glob "right" j else cellN σ.glob "left" j) :=
  Reachable.step b h

/-- One round, the inner loop: from `rj = 0` with marks `τ₀`'s it ends with
    the marks still `MarkInv`, every mark of `τ₀` kept, and both successors
    of every node marked in `τ₀` marked. -/
theorem round_wp {F : ProcTable} {Γ : Contracts} {a : GAVar} {σ τ₀ : State}
    (hl : a ≠ "left") (hr : a ≠ "right") (hwf : (Mem.of σ.glob).WF)
    (hlen : (σ.glob.arrs "left").length = (σ.glob.vars "M").toNat ∧
      (σ.glob.arrs "right").length = (σ.glob.vars "M").toNat)
    (h₀ : RF a σ τ₀) (hj₀ : τ₀.loc "rj" = 0) (hm₀ : MarkInv a σ τ₀) :
    WpD F Γ (WHILE (V "rj" <? M) (
        WHEN (A a (V "rj") ==? 1) (
          a⟦A "left" (V "rj")⟧ ::= 1 ;;
          a⟦A "right" (V "rj")⟧ ::= 1) ;;
        "rj" ::= V "rj" + 1))
      (okOnly fun τ => RF a σ τ ∧ τ.loc "rr" = τ₀.loc "rr" ∧ MarkInv a σ τ ∧
        (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ k = 1) ∧
        (∀ i, 0 ≤ i → i < σ.glob.vars "M" → mk a τ₀ i = 1 →
          mk a τ (cellN σ.glob "left" i) = 1 ∧ mk a τ (cellN σ.glob "right" i) = 1)) τ₀ := by
  have hM : ∀ τ, RF a σ τ → evalExpr M τ = .ok (σ.glob.vars "M") := fun τ h => by
    show Except.ok (τ.glob.vars "M") = _; rw [h.M]
  refine WpD.whileDo (fun τ => RF a σ τ ∧ τ.loc "rr" = τ₀.loc "rr" ∧ 0 ≤ τ.loc "rj" ∧
      τ.loc "rj" ≤ σ.glob.vars "M" ∧ MarkInv a σ τ ∧
      (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ k = 1) ∧
      (∀ i, 0 ≤ i → i < τ.loc "rj" → mk a τ₀ i = 1 →
        mk a τ (cellN σ.glob "left" i) = 1 ∧ mk a τ (cellN σ.glob "right" i) = 1))
    ⟨h₀, rfl, by omega, by have := hwf.1; have := hwf.2.1; simp only [Mem.of] at *; omega,
      hm₀, fun _ _ _ h => h, fun i hi hij => absurd hij (by omega)⟩
    (fun τ ⟨hrf, _⟩ => ⟨_, eval_lt_rj (hM τ hrf)⟩)
    (fun τ ⟨hrf, hrr, hj0, hjM, hinv, hmono, hprop⟩ hg => ?_)
    (fun τ ⟨hrf, hrr, hj0, hjM, hinv, hmono, hprop⟩ hg => ?_)
  · rw [eval_lt_rj (hM τ hrf)] at hg
    have hg : τ.loc "rj" < σ.glob.vars "M" := by simpa using hg
    have hjl : (τ.loc "rj").toNat < (τ.glob.arrs a).length := by rw [hrf.2.2.1]; omega
    rw [onOk_okOnly]
    -- the increment, from any state the test's branch leaves
    have hinc : ∀ τ₁ : State, RF a σ τ₁ → τ₁.loc "rj" = τ.loc "rj" → τ₁.loc "rr" = τ₀.loc "rr" →
        MarkInv a σ τ₁ → (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ₁ k = 1) →
        (∀ i, 0 ≤ i → i ≤ τ.loc "rj" → mk a τ₀ i = 1 →
          mk a τ₁ (cellN σ.glob "left" i) = 1 ∧ mk a τ₁ (cellN σ.glob "right" i) = 1) →
        WpD F Γ ("rj" ::= V "rj" + 1) (okOnly fun τ => RF a σ τ ∧ τ.loc "rr" = τ₀.loc "rr" ∧
          0 ≤ τ.loc "rj" ∧ τ.loc "rj" ≤ σ.glob.vars "M" ∧ MarkInv a σ τ ∧
          (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ k = 1) ∧
          (∀ i, 0 ≤ i → i < τ.loc "rj" → mk a τ₀ i = 1 →
            mk a τ (cellN σ.glob "left" i) = 1 ∧ mk a τ (cellN σ.glob "right" i) = 1)) τ₁ := by
      intro τ₁ h1 hj1 hr1 hi1 hm1 hp1
      refine .lassign eval_incr ⟨h1.lassign (.inl rfl), ?_, ?_, ?_, hi1, hm1, ?_⟩
      · simp [upd, hr1]
      · simp [upd]; omega
      · simp [upd]; omega
      · intro i hi hij
        simp only [State.updLocal, upd, ite_true] at hij
        exact hp1 i hi (by omega)
    have hrd : evalExpr (A a (V "rj")) τ = .ok (mk a τ (τ.loc "rj")) :=
      LHL.Lib.evalExpr_aread_of_lt rfl hj0 hjl
    have hguard : evalBExpr (A a (V "rj") ==? 1) τ = .ok (decide (mk a τ (τ.loc "rj") = 1)) := by
      simp only [evalBExpr, hrd]; rfl
    refine WpD.seq_ok (P := fun τ₁ => RF a σ τ₁ ∧ τ₁.loc "rj" = τ.loc "rj" ∧
        τ₁.loc "rr" = τ₀.loc "rr" ∧ MarkInv a σ τ₁ ∧
        (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ₁ k = 1) ∧
        (∀ i, 0 ≤ i → i ≤ τ.loc "rj" → mk a τ₀ i = 1 →
          mk a τ₁ (cellN σ.glob "left" i) = 1 ∧ mk a τ₁ (cellN σ.glob "right" i) = 1))
      ?_ fun τ₁ ⟨h1, hj1, hr1, hi1, hm1, hp1⟩ => hinc τ₁ h1 hj1 hr1 hi1 hm1 hp1
    by_cases hc : mk a τ (τ.loc "rj") = 1
    · -- marked: mark both successors
      refine .ite_true (by rw [hguard]; simp [hc]) ?_
      obtain ⟨⟨hl0, hl1⟩, ⟨hr0, hr1⟩⟩ := succ_facts hwf hj0 hg
      have hreach := (hinv _ hj0 hg).2 hc
      have hinv₁ := hinv.set_one hrf hl0 hl1 (reach_succ false hreach)
      have hrf₁ := hrf.store (j := cellN σ.glob "left" (τ.loc "rj")) (v := 1)
      have hinv₂ := hinv₁.set_one hrf₁ hr0 hr1 (reach_succ true hreach)
      have hll : (cellN σ.glob "left" (τ.loc "rj")).toNat < (τ.glob.arrs a).length := by
        rw [hrf.2.2.1]; omega
      refine WpD.seq_ok (.store (eval_succ hrf (Ne.symm hl) hlen.1 hj0 hg rfl) rfl hl0 hll rfl)
        fun τ₁ h₁ => ?_
      subst h₁
      have hrl : (cellN σ.glob "right" (τ.loc "rj")).toNat <
          ((τ.updArr a ((τ.glob.arrs a).set (cellN σ.glob "left" (τ.loc "rj")).toNat 1)).glob.arrs
            a).length := by rw [hrf₁.2.2.1]; omega
      refine .store (eval_succ hrf₁ (Ne.symm hr) hlen.2 hj0 hg rfl) rfl hr0 hrl ?_
      refine ⟨hrf₁.store, rfl, hrr, hinv₂, fun k hk hkM h1 => ?_, fun i hi hij h1 => ?_⟩
      · rw [mk_store_one hr0 hk hrl, mk_store_one hl0 hk hll]
        exact .inr (.inr (hmono k hk hkM h1))
      · obtain ⟨⟨hil0, -⟩, ⟨hir0, -⟩⟩ := succ_facts hwf hi (by omega)
        rw [mk_store_one hr0 hil0 hrl, mk_store_one hl0 hil0 hll, mk_store_one hr0 hir0 hrl,
          mk_store_one hl0 hir0 hll]
        by_cases hij' : i < τ.loc "rj"
        · obtain ⟨h1l, h1r⟩ := hprop i hi hij' h1
          exact ⟨.inr (.inr h1l), .inr (.inr h1r)⟩
        · have : i = τ.loc "rj" := by omega
          subst this
          exact ⟨.inr (.inl rfl), .inl rfl⟩
    · refine .ite_false (by rw [hguard]; simp [hc]) (.skip ⟨hrf, rfl, hrr, hinv, hmono, ?_⟩)
      intro i hi hij h1
      by_cases hij' : i < τ.loc "rj"
      · exact hprop i hi hij' h1
      · have : i = τ.loc "rj" := by omega
        subst this
        exact absurd (hmono _ hi hg h1) hc
  · rw [eval_lt_rj (hM τ hrf)] at hg
    have hjM' : τ.loc "rj" = σ.glob.vars "M" := by simp at hg; omega
    exact ⟨hrf, hrr, hinv, hmono, fun i hi hiM h1 => hprop i hi (by omega) h1⟩

/-- The rounds: from marks on exactly the roots, `rr = 0`, they end with
    every node a path of at most `M` edges reaches marked. -/
theorem rounds_wp {F : ProcTable} {Γ : Contracts} {a : GAVar} {σ τ₀ : State}
    (hl : a ≠ "left") (hr : a ≠ "right") (hwf : (Mem.of σ.glob).WF)
    (hlen : (σ.glob.arrs "left").length = (σ.glob.vars "M").toNat ∧
      (σ.glob.arrs "right").length = (σ.glob.vars "M").toNat)
    (h₀ : RF a σ τ₀) (hr₀ : τ₀.loc "rr" = 0) (hm₀ : MarkInv a σ τ₀)
    (hc₀ : ∀ k, ReachIn (Mem.of σ.glob) 0 k → mk a τ₀ k = 1) :
    WpD F Γ (WHILE (V "rr" <? M) (
        "rj" ::= 0 ;;
        WHILE (V "rj" <? M) (
          WHEN (A a (V "rj") ==? 1) (
            a⟦A "left" (V "rj")⟧ ::= 1 ;;
            a⟦A "right" (V "rj")⟧ ::= 1) ;;
          "rj" ::= V "rj" + 1) ;;
        "rr" ::= V "rr" + 1))
      (okOnly fun τ => RF a σ τ ∧ MarkInv a σ τ ∧
        ∀ k, ReachIn (Mem.of σ.glob) (σ.glob.vars "M").toNat k → mk a τ k = 1) τ₀ := by
  have hM : ∀ τ, RF a σ τ → evalExpr M τ = .ok (σ.glob.vars "M") := fun τ h => by
    show Except.ok (τ.glob.vars "M") = _; rw [h.M]
  refine WpD.whileDo (fun τ => RF a σ τ ∧ 0 ≤ τ.loc "rr" ∧ τ.loc "rr" ≤ σ.glob.vars "M" ∧
      MarkInv a σ τ ∧ ∀ k, ReachIn (Mem.of σ.glob) (τ.loc "rr").toNat k → mk a τ k = 1)
    ⟨h₀, by omega, by have := hwf.1; have := hwf.2.1; simp only [Mem.of] at *; omega, hm₀,
      by rw [hr₀]; exact hc₀⟩
    (fun τ ⟨hrf, _⟩ => ⟨_, eval_lt_rr (hM τ hrf)⟩)
    (fun τ ⟨hrf, hr0, hrM, hinv, hcomp⟩ hg => ?_)
    (fun τ ⟨hrf, hr0, hrM, hinv, hcomp⟩ hg => ?_)
  · rw [eval_lt_rr (hM τ hrf)] at hg
    have hg : τ.loc "rr" < σ.glob.vars "M" := by simpa using hg
    rw [onOk_okOnly]
    refine WpD.seq_ok (.lassign rfl rfl) fun τ₁ h₁ => ?_
    subst h₁
    have hrf₁ := hrf.lassign (x := "rj") (v := 0) (.inl rfl)
    have hrr₁ : (τ.updLocal "rj" 0).loc "rr" = τ.loc "rr" := by simp [upd]
    refine WpD.seq_ok (round_wp hl hr hwf hlen hrf₁ (by simp [upd]) hinv)
      fun τ₂ ⟨hrf₂, hrr₂, hinv₂, hmono, hprop⟩ => ?_
    refine .lassign eval_incr ⟨hrf₂.lassign (.inr rfl), ?_, ?_, hinv₂, fun k hk => ?_⟩
    · simp [upd]; omega
    · simp [upd]; omega
    · simp only [mk_updLocal]
      simp only [State.updLocal, upd, ite_true] at hk
      rw [hrr₂, hrr₁, show (τ.loc "rr" + 1).toNat = (τ.loc "rr").toNat + 1 by omega] at hk
      rcases hk with hk | ⟨i, b, hi, rfl⟩
      · have hn := ReachGraph.reachable_node hwf hk.reachable
        exact hmono k hn.1 hn.2 (hcomp k hk)
      · have hn := ReachGraph.reachable_node hwf hi.reachable
        obtain ⟨hpl, hpr⟩ := hprop i hn.1 hn.2 (hcomp i hi)
        cases b
        · exact hpl
        · exact hpr
  · rw [eval_lt_rr (hM τ hrf)] at hg
    have hrM' : τ.loc "rr" = σ.glob.vars "M" := by simp at hg; omega
    exact ⟨hrf, hinv, by rw [← hrM']; exact hcomp⟩

/-- Marks that are `MarkInv` and mark every node a path of at most `M` edges
    reaches are `reachMarks`. -/
theorem marks_eq {a : GAVar} {σ τ : State} (hwf : (Mem.of σ.glob).WF) (hrf : RF a σ τ)
    (hinv : MarkInv a σ τ)
    (hcomp : ∀ k, ReachIn (Mem.of σ.glob) (σ.glob.vars "M").toNat k → mk a τ k = 1) :
    τ.glob.arrs a = reachMarks σ.glob := by
  apply List.ext_getElem (by simp [reachMarks, hrf.2.2.1])
  intro i hi _
  simp only [reachMarks, List.getElem_ofFn]
  have hmk : mk a τ (i : Int) = (τ.glob.arrs a)[i] := by simp [mk, hi]
  have hiM : (i : Int) < σ.glob.vars "M" := by have := hrf.2.2.1; omega
  rw [← hmk]
  by_cases hreach : Reachable (Mem.of σ.glob) (i : Int)
  · rw [ite_eq_left hreach]
    exact hcomp _ (ReachGraph.reachIn_of_reachable hwf hreach)
  · rw [ite_eq_right hreach]
    rcases (hinv i (by omega) hiM).1 with h | h
    · exact h
    · exact absurd ((hinv i (by omega) hiM).2 h) hreach

/-! ## The whole code -/

/-- **What `reachCode a` computes.**  From a well-formed memory whose
    `left`, `right` and `a` have `M` cells, every run that ends falls
    through with the marks in `a` (`reachGlob`), every other local as it
    was. -/
theorem reachCode_wp {F : ProcTable} {Γ : Contracts} {a : GAVar} {σ : State}
    (hl : a ≠ "left") (hr : a ≠ "right") (hwf : (Mem.of σ.glob).WF)
    (hlen : (σ.glob.arrs "left").length = (σ.glob.vars "M").toNat ∧
      (σ.glob.arrs "right").length = (σ.glob.vars "M").toNat ∧
      (σ.glob.arrs a).length = (σ.glob.vars "M").toNat) :
    WpD F Γ (reachCode a) (okOnly fun τ => τ.glob = reachGlob a σ.glob ∧
      ∀ y : Var, y ≠ "rj" → y ≠ "rr" → τ.loc y = σ.loc y) σ := by
  have hR2 : 2 ≤ σ.glob.vars "R" := hwf.1
  have hRM : σ.glob.vars "R" ≤ σ.glob.vars "M" := hwf.2.1
  have hrf₀ : RF a σ σ := ⟨rfl, fun _ _ => rfl, hlen.2.2, fun _ _ _ => rfl⟩
  have hM : ∀ τ, RF a σ τ → evalExpr M τ = .ok (σ.glob.vars "M") := fun τ h => by
    show Except.ok (τ.glob.vars "M") = _; rw [h.M]
  have hR : ∀ τ, RF a σ τ → evalExpr R τ = .ok (σ.glob.vars "R") := fun τ h => by
    show Except.ok (τ.glob.vars "R") = _; rw [h.1]
  unfold reachCode
  refine WpD.seq_ok (.lassign rfl rfl) fun τ₁ h₁ => ?_
  subst h₁
  refine WpD.seq_ok (fill_wp (fun k => mk a σ k) (by omega) (Int.le_refl _) hM (fun _ => rfl)
    (hrf₀.lassign (.inl rfl)) (by simp [upd]) (fun _ _ _ => rfl))
    fun τ₂ ⟨hrf₂, hc₂⟩ => ?_
  refine WpD.seq_ok (.lassign rfl rfl) fun τ₃ h₃ => ?_
  subst h₃
  refine WpD.seq_ok (fill_wp (fun k => if k < σ.glob.vars "M" then 0 else mk a σ k) (by omega)
    hRM hR (fun _ => rfl) (hrf₂.lassign (.inl rfl)) (by simp [upd])
    (fun k hk hkM => hc₂ k hk hkM)) fun τ₄ ⟨hrf₄, hc₄⟩ => ?_
  have hmk₄ : ∀ k, 0 ≤ k → k < σ.glob.vars "M" →
      mk a τ₄ k = if k < σ.glob.vars "R" then 1 else 0 := fun k hk hkM => by
    simp [hc₄ k hk hkM, hkM]
  refine WpD.seq_ok (.lassign rfl rfl) fun τ₅ h₅ => ?_
  subst h₅
  have hinv₅ : MarkInv a σ (τ₄.updLocal "rr" 0) := by
    intro k hk hkM
    simp only [mk_updLocal, hmk₄ k hk hkM]
    refine ⟨by split <;> simp, fun h1 => ?_⟩
    split at h1
    · exact .root ⟨hk, by assumption⟩
    · simp at h1
  refine (rounds_wp hl hr hwf ⟨hlen.1, hlen.2.1⟩ (hrf₄.lassign (.inr rfl))
    (by simp [upd]) hinv₅ fun k ⟨hk0, hkR⟩ => ?_).okOnly_mono ?_
  · simp only [mk_updLocal, hmk₄ k hk0 (by simp only [Mem.of] at hkR; omega)]
    rw [ite_eq_left (by simpa only [Mem.of] using hkR)]
  · rintro τ ⟨hrf, hinv, hcomp⟩
    refine ⟨?_, hrf.2.2.2⟩
    have hm := marks_eq hwf hrf hinv hcomp
    obtain ⟨hv, ha, -, -⟩ := hrf
    simp only [reachGlob]
    cases hτ : τ.glob with
    | mk vs as =>
      rw [hτ] at hv ha hm
      simp only at hv ha hm
      subst hv
      congr 1
      funext b
      by_cases hb : b = a
      · subst hb; simp [upd, hm]
      · simp [upd, hb, ha b hb]

end OnTheFlyGC.ReachCode

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/Facts.lean` -/

namespace OnTheFlyGC

open LHL LHL.Conc LHL.Conc.RG LHL.WP
open Graph (Mem Reachable PropTo BW P1 P2 P3 Edge cellN)

/-! ## The shared state -/

/-- What always holds of the shared state. -/
structure Base (γ : GlobalState) : Prop where
  wf : (Mem.of γ).WF
  colOk : (Mem.of γ).ColOk
  lenLeft : (γ.arrs "left").length = (γ.vars "M").toNat
  lenRight : (γ.arrs "right").length = (γ.vars "M").toNat
  lenCol : (γ.arrs "col").length = (γ.vars "M").toNat
  lenMreach : (γ.arrs "mreach").length = (γ.vars "M").toNat
  lenCreach : (γ.arrs "creach").length = (γ.vars "M").toNat

/-- The five arrays have `M` cells. -/
def Lens (γ : GlobalState) : Prop :=
  (γ.arrs "left").length = (γ.vars "M").toNat ∧ (γ.arrs "right").length = (γ.vars "M").toNat ∧
    (γ.arrs "col").length = (γ.vars "M").toNat ∧ (γ.arrs "mreach").length = (γ.vars "M").toNat ∧
    (γ.arrs "creach").length = (γ.vars "M").toNat

/-- Every entry state's arrays have `M` cells. -/
theorem lens_of_entry {m c : CCmd} {σ : State} (h : (program m c).IsEntryState σ) : Lens σ.glob := by
  obtain ⟨gv, contents, rfl, hlen⟩ := h
  have h1 := hlen "left"; have h2 := hlen "right"; have h3 := hlen "col"
  have h4 := hlen "mreach"; have h5 := hlen "creach"
  simp only [program, arrays, findSize, M] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem cellN_eq_cell {σ : State} {a : GAVar} {j : Int} (hj : 0 ≤ j) :
    cellN σ.glob a j = cell σ a j := by
  simp [cellN, cell, hj]

/-- The precondition and the arrays' sizes give `Base`. -/
theorem base_of_pre {σ : State} (hpre : pre σ) (hlen : Lens σ.glob) : Base σ.glob := by
  obtain ⟨hR, hRM, he⟩ := hpre
  obtain ⟨h1, h2, h3, h4, h5⟩ := hlen
  refine ⟨⟨hR, hRM, fun j hj => ?_⟩, fun j hj => ?_, h1, h2, h3, h4, h5⟩
  · obtain ⟨hl, hr, -⟩ := he j hj.1 hj.2
    simp only [Mem.of, Mem.node, cellN_eq_cell hj.1] at hl hr ⊢
    exact ⟨hl, hr⟩
  · obtain ⟨-, -, hc⟩ := he j hj.1 hj.2
    simp only [Mem.of, cellN_eq_cell hj.1]
    omega

/-- `Base` of a new shared state, from the old one's: the memory well
    formed with valid colours, `M` kept, every array's length kept. -/
theorem Base.of {γ γ' : GlobalState} (h : Base γ) (hwf : (Mem.of γ').WF) (hc : (Mem.of γ').ColOk)
    (hM : γ'.vars "M" = γ.vars "M") (hlen : ∀ b, (γ'.arrs b).length = (γ.arrs b).length) :
    Base γ' :=
  ⟨hwf, hc, by rw [hlen, hM, h.lenLeft], by rw [hlen, hM, h.lenRight], by rw [hlen, hM, h.lenCol],
    by rw [hlen, hM, h.lenMreach], by rw [hlen, hM, h.lenCreach]⟩

theorem Base.two_le_M {γ : GlobalState} (h : Base γ) : 2 ≤ γ.vars "M" := by
  have h1 : 2 ≤ γ.vars "R" := h.wf.1
  have h2 : γ.vars "R" ≤ γ.vars "M" := h.wf.2.1
  omega

@[simp] theorem Mem.of_M {γ : GlobalState} : (Mem.of γ).M = γ.vars "M" := rfl
@[simp] theorem Mem.of_R {γ : GlobalState} : (Mem.of γ).R = γ.vars "R" := rfl

/-! ## States after a step -/

@[simp] theorem loc_updArr {τ : State} {b : GAVar} {l : List Int} : (τ.updArr b l).loc = τ.loc :=
  rfl
@[simp] theorem glob_updLocal {τ : State} {x : Var} {v : Int} : (τ.updLocal x v).glob = τ.glob :=
  rfl
@[simp] theorem loc_updLocal {τ : State} {x : Var} {v : Int} :
    (τ.updLocal x v).loc = upd τ.loc x v := rfl
@[simp] theorem vars_updArr {τ : State} {b : GAVar} {l : List Int} :
    (τ.updArr b l).glob.vars = τ.glob.vars := rfl
theorem arrs_updArr {τ : State} {b c : GAVar} {l : List Int} :
    (τ.updArr b l).glob.arrs c = if c = b then l else τ.glob.arrs c := rfl
@[simp] theorem arrs_updArr_self {τ : State} {b : GAVar} {l : List Int} :
    (τ.updArr b l).glob.arrs b = l := by simp [arrs_updArr]
theorem arrs_updArr_ne {τ : State} {b c : GAVar} {l : List Int} (h : c ≠ b) :
    (τ.updArr b l).glob.arrs c = τ.glob.arrs c := by simp [arrs_updArr, h]
theorem length_updArr_set {τ : State} {b c : GAVar} {k : Nat} {v : Int} :
    ((τ.updArr b ((τ.glob.arrs b).set k v)).glob.arrs c).length = (τ.glob.arrs c).length := by
  by_cases h : c = b
  · subst h; simp
  · rw [arrs_updArr_ne h]

/-! ## Evaluation -/

/-- An array read in bounds, as `cellN`. -/
theorem eval_read {σ : State} {a : GAVar} {e : Expr} {i : Int} (he : evalExpr e σ = .ok i)
    (h0 : 0 ≤ i) (hl : i.toNat < (σ.glob.arrs a).length) :
    evalExpr (A a e) σ = .ok (cellN σ.glob a i) := by
  rw [LHL.Lib.evalExpr_aread_of_lt he h0 hl]
  simp [cellN, h0]

/-- A read of `left`, `right` or `col` at a node of a `Base` state. -/
theorem eval_node {σ : State} (hb : Base σ.glob) {a : GAVar}
    (ha : a = "left" ∨ a = "right" ∨ a = "col") {e : Expr} {i : Int} (he : evalExpr e σ = .ok i)
    (hn : (Mem.of σ.glob).node i) : evalExpr (A a e) σ = .ok (cellN σ.glob a i) := by
  obtain ⟨h0, hM⟩ := hn
  simp only [Mem.of_M] at hM
  refine eval_read he h0 ?_
  rcases ha with rfl | rfl | rfl
  · rw [hb.lenLeft]; omega
  · rw [hb.lenRight]; omega
  · rw [hb.lenCol]; omega

theorem eval_eq {σ : State} {e₁ e₂ : Expr} {v₁ v₂ : Int} (h₁ : evalExpr e₁ σ = .ok v₁)
    (h₂ : evalExpr e₂ σ = .ok v₂) : evalBExpr (e₁ ==? e₂) σ = .ok (decide (v₁ = v₂)) := by
  simp only [evalBExpr, h₁, h₂]; rfl

theorem eval_lt {σ : State} {e₁ e₂ : Expr} {v₁ v₂ : Int} (h₁ : evalExpr e₁ σ = .ok v₁)
    (h₂ : evalExpr e₂ σ = .ok v₂) : evalBExpr (e₁ <? e₂) σ = .ok (decide (v₁ < v₂)) := by
  simp only [evalBExpr, h₁, h₂]; rfl

theorem eval_le {σ : State} {e₁ e₂ : Expr} {v₁ v₂ : Int} (h₁ : evalExpr e₁ σ = .ok v₁)
    (h₂ : evalExpr e₂ σ = .ok v₂) : evalBExpr (e₁ <=? e₂) σ = .ok (decide (v₁ ≤ v₂)) := by
  simp only [evalBExpr, h₁, h₂]; rfl

theorem cellN_node {γ : GlobalState} {a : GAVar} {j : Int} (hj : 0 ≤ j) :
    cellN γ a j = (γ.arrs a)[j.toNat]?.getD 0 := by
  simp [cellN, hj]

/-! ## Atomic bodies by WP -/

/-- An atomic body's premise from a WP derivation whose exits all fall
    through into `P`, every state of `P` reached by a guarantee step. -/
theorem atomicPost_of_wp {Gh : Type} {F : ProcTable} {Gu : Act Gh} {c : Cmd} {Q : GAssn Gh}
    {R : Option Int → GAssn Gh} {g : Gh} {σ : State} {P : Assn}
    (d : WpD F (fun _ => Contract.unusable) c (okOnly P) σ)
    (h : ∀ τ, P τ → ∃ g', Guar Gu g σ g' τ ∧ Q g' τ) : AtomicPost F Gu c Q R g σ :=
  AtomicPost.of_wp (Γ := fun _ => Contract.unusable) (fun _ _ _ _ hpre => False.elim hpre)
    (d.conseq fun e he => match e, he with
    | .ok τ, he => h τ he)

/-! ## Shading -/

/-- The state after shading node `j`. -/
def shadeSt (σ : State) (j : Int) : State :=
  if cellN σ.glob "col" j = white then σ.updArr "col" ((σ.glob.arrs "col").set j.toNat grey) else σ

/-- `shade e`, `e` evaluating to a cell `j` of `col`, ends in `shadeSt σ j`. -/
theorem shade_wp {F : ProcTable} {Γ : Contracts} {σ : State} {e : Expr} {j : Int}
    (he : evalExpr e σ = .ok j) (hj0 : 0 ≤ j) (hjl : j.toNat < (σ.glob.arrs "col").length) :
    WpD F Γ (shade e) (okOnly fun τ => τ = shadeSt σ j) σ := by
  have hr := eval_read (a := "col") he hj0 hjl
  by_cases hw : cellN σ.glob "col" j = white
  · refine .ite_true (by rw [eval_eq hr rfl]; simp [hw]) (.store he rfl hj0 hjl ?_)
    show _ = shadeSt σ j
    simp [shadeSt, hw]
  · refine .ite_false (by rw [eval_eq hr rfl]; simp [hw]) (.skip ?_)
    show _ = shadeSt σ j
    simp [shadeSt, hw]

@[simp] theorem shadeSt_loc {σ : State} {j : Int} : (shadeSt σ j).loc = σ.loc := by
  unfold shadeSt; split <;> rfl

@[simp] theorem shadeSt_vars {σ : State} {j : Int} : (shadeSt σ j).glob.vars = σ.glob.vars := by
  unfold shadeSt; split <;> rfl

theorem shadeSt_arrs {σ : State} {j : Int} {a : GAVar} (ha : a ≠ "col") :
    (shadeSt σ j).glob.arrs a = σ.glob.arrs a := by
  unfold shadeSt; split
  · exact arrs_updArr_ne ha
  · rfl

theorem shadeSt_len {σ : State} {j : Int} {a : GAVar} :
    ((shadeSt σ j).glob.arrs a).length = (σ.glob.arrs a).length := by
  unfold shadeSt; split
  · exact length_updArr_set
  · rfl

theorem of_shadeSt {σ : State} {j : Int} (hj0 : 0 ≤ j) (hjl : j.toNat < (σ.glob.arrs "col").length) :
    Mem.of (shadeSt σ j).glob = (Mem.of σ.glob).shade j := by
  have hc : (Mem.of σ.glob).col j = cellN σ.glob "col" j := rfl
  unfold shadeSt Mem.shade
  rw [hc]
  split
  · exact Graph.of_store_col hj0 hjl
  · rfl

theorem base_shadeSt {σ : State} {j : Int} (hb : Base σ.glob) (hj0 : 0 ≤ j)
    (hjl : j.toNat < (σ.glob.arrs "col").length) : Base (shadeSt σ j).glob := by
  have h := of_shadeSt hj0 hjl
  exact hb.of (by rw [h]; exact Graph.WF.shade hb.wf) (by rw [h]; exact Graph.ColOk.shade hb.colOk _)
    (by rw [shadeSt_vars]) fun _ => shadeSt_len

/-- A node's index is in bounds of `col`. -/
theorem col_bound {γ : GlobalState} (hb : Base γ) {j : Int} (hn : (Mem.of γ).node j) :
    j.toNat < (γ.arrs "col").length := by
  obtain ⟨h0, hM⟩ := hn; simp only [Mem.of_M] at hM; rw [hb.lenCol]; omega

/-! ## The collector's phase assertions (Leanified's `CoarseInv.lean`) -/

/-- No node is black. -/
def NoBlack (g : Mem) : Prop := ∀ j, g.node j → g.col j ≠ black

/-- The roots below `n` are not white. -/
def RootsBelow (g : Mem) (n : Int) : Prop := ∀ j, 0 ≤ j → j < n → g.col j ≠ white

/-- `x` is among the `M - k` nodes before `i` (modulo `M`): those the
    marking cycle examined since `k` was last set to `M`. -/
def Seen (g : Mem) (i k x : Int) : Prop := ∃ d, 1 ≤ d ∧ d ≤ g.M - k ∧ x = (i - d) % g.M

/-- The scan's argument (§4): the target state, or a grey node the scan
    has not examined. -/
def Scan (g : Mem) (i k : Int) : Prop :=
  (g.NoGrey ∧ g.NoWhiteReach) ∨ ∃ x, ¬ Seen g i k x ∧ g.col x = grey

/-- `Scan`, the grey node being other than `i`: after reading `col[i]` not
    grey. -/
def Scan' (g : Mem) (i k : Int) : Prop :=
  (g.NoGrey ∧ g.NoWhiteReach) ∨ ∃ x, ¬ Seen g i k x ∧ x ≠ i ∧ g.col x = grey

/-- The appending cycle's invariant at node `i` (§4). -/
def AppInv (g : Mem) (i : Int) : Prop :=
  (∀ j, g.node j → j < i → g.col j ≠ black) ∧
    ∀ j, g.node j → i ≤ j → g.col j ≠ grey ∧ (g.col j = white → ¬ Reachable g j)

theorem P3.of_P1 {g : Mem} (h : P1 g) (last : Edge) : P3 g last := fun e he => (h e he).elim

theorem P1.of_noBlack {g : Mem} (h : NoBlack g) : P1 g := fun _ he => h _ he.1 he.2.1

theorem noBlack_of_pre {σ : State} (hpre : pre σ) : NoBlack (Mem.of σ.glob) := by
  intro j hj
  obtain ⟨-, -, he⟩ := hpre
  obtain ⟨-, -, hc⟩ := he j hj.1 hj.2
  simp only [Mem.of, cellN_eq_cell hj.1, white, grey, black] at hc ⊢
  omega

/-- A grey cell is a node's: `Mem.of` reads white outside the array. -/
theorem node_of_grey {γ : GlobalState} (hB : Base γ) {x : Int} (h : (Mem.of γ).col x = grey) :
    (Mem.of γ).node x := by
  simp only [Mem.of, cellN] at h
  by_cases h0 : 0 ≤ x
  · rw [ite_eq_left h0] at h
    refine ⟨h0, ?_⟩
    have hl : x.toNat < (γ.arrs "col").length := by
      refine Classical.byContradiction fun hl => ?_
      rw [List.getElem?_eq_none (by omega)] at h
      exact absurd h (by decide)
    rw [hB.lenCol] at hl
    simp only [Mem.of_M]
    omega
  · rw [ite_eq_right h0] at h
    exact absurd h (by decide)

/-! ### Indices modulo `M` -/

theorem emod_small {M y : Int} (h1 : -M ≤ y) (h2 : y < M) :
    y % M = if 0 ≤ y then y else y + M := by
  split
  · exact Int.emod_eq_of_lt ‹_› h2
  · rw [← Int.add_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The nodes the scan has examined, without `%`: those at distance at
    most `M - k` behind `i`. -/
theorem seen_iff {g : Mem} {i k x : Int} (hM : 0 < g.M) (hi0 : 0 ≤ i) (hiM : i < g.M)
    (hk : 0 ≤ k) :
    Seen g i k x ↔
      (0 ≤ x ∧ x < i ∧ i - x ≤ g.M - k) ∨ (i ≤ x ∧ x < g.M ∧ i - x + g.M ≤ g.M - k) := by
  constructor
  · rintro ⟨d, hd1, hd2, rfl⟩
    rw [emod_small (by omega) (by omega)]
    split <;> omega
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨i - x, by omega, h3, ?_⟩
      rw [emod_small (by omega) (by omega)]
      split <;> omega
    · refine ⟨i - x + g.M, by omega, h3, ?_⟩
      rw [emod_small (by omega) (by omega)]
      split <;> omega

/-- With `k = M` the scan has examined nothing. -/
theorem not_seen_M {g : Mem} {i x : Int} : ¬ Seen g i g.M x := by
  rintro ⟨d, h1, h2, _⟩
  omega

theorem succ_emod {M i : Int} (h0 : 0 ≤ i) (h1 : i < M) :
    (i + 1) % M = if i + 1 < M then i + 1 else 0 := by
  split
  · exact Int.emod_eq_of_lt (by omega) ‹_›
  · rw [show i + 1 = M by omega, Int.emod_self]

/-- After `k := k - 1` and the increment of `i`, the nodes examined are
    those examined before and `i`. -/
theorem seen_succ {g : Mem} {i k x : Int} (hi0 : 0 ≤ i) (hiM : i < g.M) (hk0 : 0 < k)
    (hkM : k ≤ g.M) (h : Seen g ((i + 1) % g.M) (k - 1) x) : Seen g i k x ∨ x = i := by
  have hM : 0 < g.M := by omega
  rw [succ_emod hi0 hiM] at h
  rw [seen_iff hM hi0 hiM (by omega)]
  split at h
  · rw [seen_iff hM (by omega) ‹_› (by omega)] at h
    omega
  · rw [seen_iff hM (by omega) (by omega) (by omega)] at h
    omega

/-- With `k = 0` the scan has examined every node. -/
theorem seen_zero {g : Mem} {i x : Int} (hi0 : 0 ≤ i) (hiM : i < g.M) (hx : g.node x) :
    Seen g i 0 x := by
  rw [seen_iff (by omega) hi0 hiM (Int.le_refl 0)]
  obtain ⟨h1, h2⟩ := hx
  omega

/-- With `k = M` the scan's argument holds under P2 alone: a grey node, or
    none and the target state. -/
theorem Scan.of_P2 {g : Mem} (h : P2 g) (j : Int) : Scan g j g.M := by
  by_cases hx : ∃ x, g.col x = grey
  · obtain ⟨x, hx⟩ := hx
    exact .inr ⟨x, not_seen_M, hx⟩
  · have hng : g.NoGrey := fun x hg => hx ⟨x, hg⟩
    exact .inl ⟨hng, Graph.NoWhiteReach.of_P2 h hng⟩

/-- Reading `col[i]` not grey: the grey node of the scan's argument is not
    `i`. -/
theorem Scan.scan' {g : Mem} {i k : Int} (h : Scan g i k) (hi : g.col i ≠ grey) : Scan' g i k := by
  rcases h with h | ⟨x, hx, hg⟩
  · exact .inl h
  · exact .inr ⟨x, hx, fun e => hi (e ▸ hg), hg⟩

/-- `Scan'` after `k := k - 1` and the increment of `i`. -/
theorem Scan'.next {g : Mem} {i k : Int} (hi0 : 0 ≤ i) (hiM : i < g.M) (hk0 : 0 < k)
    (hkM : k ≤ g.M) (h : Scan' g i k) : Scan g ((i + 1) % g.M) (k - 1) := by
  rcases h with h | ⟨x, hx, hxi, hg⟩
  · exact .inl h
  · refine .inr ⟨x, fun hs => ?_, hg⟩
    rcases seen_succ hi0 hiM hk0 hkM hs with hs | rfl
    · exact hx hs
    · exact hxi rfl

/-- At `k = 0` no node is grey (every node examined), so the target
    state. -/
theorem Scan.done {γ : GlobalState} (hB : Base γ) {i : Int} (hi0 : 0 ≤ i)
    (hiM : i < (Mem.of γ).M) (h : Scan (Mem.of γ) i 0) :
    (Mem.of γ).NoGrey ∧ (Mem.of γ).NoWhiteReach := by
  rcases h with h | ⟨x, hx, hg⟩
  · exact h
  · exact absurd (seen_zero hi0 hiM (node_of_grey hB hg)) hx

/-! ### The appending invariant -/

theorem AppInv.start {g : Mem} (hg : g.NoGrey) (hw : g.NoWhiteReach) : AppInv g 0 :=
  ⟨fun _ hj hlt => absurd hj.1 (by omega), fun j _ _ => ⟨hg j, fun hc hr => hw j hr hc⟩⟩

theorem AppInv.noBlack {g : Mem} {i : Int} (h : AppInv g i) (hi : g.M ≤ i) : NoBlack g :=
  fun j hj => h.1 j hj (by have := hj.2; omega)

/-- Node `i` is white and garbage, or black. -/
theorem AppInv.read {g : Mem} {i : Int} (h : AppInv g i) (hc : g.ColOk) (hi : g.node i) :
    (g.col i = white ∧ ¬ Reachable g i) ∨ g.col i = black := by
  obtain ⟨hg, hw⟩ := h.2 i hi (Int.le_refl i)
  rcases hc i hi with h' | h' | h'
  · exact .inl ⟨h', hw h'⟩
  · exact absurd h' hg
  · exact .inr h'

theorem AppInv.whiten {g : Mem} {i : Int} (h : AppInv g i) :
    AppInv (g.setCol i white) (i + 1) := by
  refine ⟨fun j hj hlt => ?_, fun j hj hle => ?_⟩
  · simp only [Mem.col_setCol]
    split
    · decide
    · exact h.1 j hj (by omega)
  · have hji : j ≠ i := by omega
    simp only [Mem.col_setCol, ite_eq_right hji, Graph.reachable_setCol]
    exact h.2 j hj (by omega)

theorem AppInv.append {g : Mem} {i : Int} (hwf : g.WF) (h : AppInv g i) (hi : g.node i)
    (hiw : g.col i = white) (hg : ¬ Reachable g i) : AppInv (g.append i) (i + 1) := by
  have hcol : (g.append i).col = g.col := by simp [Mem.append]
  refine ⟨fun j hj hlt => ?_, fun j hj hle => ?_⟩
  · rw [hcol]
    by_cases hji : j = i
    · subst hji; rw [hiw]; decide
    · exact h.1 j (by simpa [Mem.node, Mem.append] using hj) (by omega)
  · rw [hcol, Graph.reachable_append hwf hi hg]
    have hj' : g.node j := by simpa [Mem.node, Mem.append] using hj
    obtain ⟨h1, h2⟩ := h.2 j hj' (by omega)
    exact ⟨h1, fun hw hr => hr.elim (h2 hw) (by omega)⟩

/-! ## Recolouring and appending -/

/-- A colour stored at a node: the memory recoloured, `Base` kept. -/
theorem base_store_col {σ : State} {k v : Int} (h : Base σ.glob) (hk : 0 ≤ k)
    (hkM : k < σ.glob.vars "M") (hv : v = white ∨ v = grey ∨ v = black) :
    Base (σ.updArr "col" ((σ.glob.arrs "col").set k.toNat v)).glob ∧
      Mem.of (σ.updArr "col" ((σ.glob.arrs "col").set k.toNat v)).glob =
        (Mem.of σ.glob).setCol k v := by
  have hlen : k.toNat < (σ.glob.arrs "col").length := by have := h.lenCol; omega
  have heq := Graph.of_store_col (v := v) hk hlen
  refine ⟨h.of ?_ ?_ rfl fun _ => length_updArr_set, heq⟩
  · rw [heq]; exact Graph.WF.setCol h.wf
  · rw [heq]
    intro x hx
    simp only [Mem.col_setCol]
    split
    · exact hv
    · exact h.colOk x hx

/-- The atomic append from `σ`, node `i` garbage: every run that ends
    leaves `Base`, node `i` appended, `M`, `R`, `mreach` and the locals
    other than `reachCode`'s counters as they were. -/
theorem appendChecked_wp {F : ProcTable} {Γ : Contracts} {σ : State} (hb : Base σ.glob)
    (h0 : 0 ≤ σ.loc "i") (hM : σ.loc "i" < σ.glob.vars "M")
    (hg : ¬ Reachable (Mem.of σ.glob) (σ.loc "i")) :
    WpD F Γ appendChecked (okOnly fun τ => Base τ.glob ∧
      Mem.of τ.glob = (Mem.of σ.glob).append (σ.loc "i") ∧ τ.glob.vars = σ.glob.vars ∧
      τ.glob.arrs "mreach" = σ.glob.arrs "mreach" ∧
      ∀ y : Var, y ≠ "rj" → y ≠ "rr" → τ.loc y = σ.loc y) σ := by
  have hM2 := hb.two_le_M
  unfold appendChecked
  refine WpD.seq_ok (ReachCode.reachCode_wp (by decide) (by decide) hb.wf
    ⟨hb.lenLeft, hb.lenRight, hb.lenCreach⟩) fun τ ⟨hτ, hloc⟩ => ?_
  have hi : τ.loc "i" = σ.loc "i" := hloc _ (by decide) (by decide)
  have hvars : τ.glob.vars = σ.glob.vars := by rw [hτ]; rfl
  have harr : ∀ b : GAVar, b ≠ "creach" → τ.glob.arrs b = σ.glob.arrs b := fun b hb' => by
    rw [hτ]; simp [ReachCode.reachGlob, upd, hb']
  have hmem : Mem.of τ.glob = Mem.of σ.glob := by
    rw [hτ]; exact Graph.of_store_other (by decide) (by decide) (by decide)
  have hlen : ∀ b, (τ.glob.arrs b).length = (σ.glob.arrs b).length := fun b => by
    by_cases hb' : b = "creach"
    · subst hb'; rw [hτ]; simp [ReachCode.reachGlob, upd, ReachCode.reachMarks, hb.lenCreach]
    · rw [harr b hb']
  have hcr : (A "creach" (V "i") ==? 1) = (A "creach" (V "i") ==? 1) := rfl
  -- node `i` is unmarked
  have hci : evalExpr (A "creach" (V "i")) τ = .ok 0 := by
    have hil : (τ.loc "i").toNat < (τ.glob.arrs "creach").length := by
      rw [hlen, hb.lenCreach]; omega
    rw [eval_read rfl (by rw [hi]; exact h0) hil, hτ]
    simp only [ReachCode.reachGlob, cellN, ReachCode.reachMarks, hi, h0, upd, ite_true]
    have : (σ.loc "i").toNat < (σ.glob.vars "M").toNat := by omega
    simp [this, Int.toNat_of_nonneg h0, hg]
  clear hcr
  refine .ite_false (by rw [eval_eq hci rfl]; rfl) ?_
  -- the three stores
  have hl1 : (FREE : Int).toNat < (τ.glob.arrs "left").length := by
    rw [hlen, hb.lenLeft]; simp only [FREE]; omega
  have hil : (τ.loc "i").toNat < (τ.glob.arrs "left").length := by rw [hlen, hb.lenLeft]; omega
  have hfree : evalExpr (A "left" (Expr.lit FREE)) τ = .ok ((Mem.of σ.glob).left FREE) := by
    rw [eval_read rfl (by decide) hl1, ← hmem]; rfl
  refine WpD.seq_ok (.store rfl hfree (by rw [hi]; exact h0) hil rfl) fun τ₁ h₁ => ?_
  have hm₁ : Mem.of τ₁.glob =
      (Mem.of σ.glob).redirect (σ.loc "i", false) ((Mem.of σ.glob).left FREE) := by
    rw [← h₁, Graph.of_store_left (by rw [hi]; exact h0) hil, hmem, hi]
  have hlen₁ : ∀ b, (τ₁.glob.arrs b).length = (σ.glob.arrs b).length := by
    intro b; rw [← h₁, length_updArr_set, hlen]
  have hv₁ : τ₁.glob.vars = σ.glob.vars := by rw [← h₁]; exact hvars
  have hloc₁ : τ₁.loc = τ.loc := by rw [← h₁]; rfl
  have hmr₁ : τ₁.glob.arrs "mreach" = σ.glob.arrs "mreach" := by
    rw [← h₁, arrs_updArr_ne (by decide)]; exact harr _ (by decide)
  have hi₁ : τ₁.loc "i" = σ.loc "i" := by rw [hloc₁, hi]
  have hir : (τ₁.loc "i").toNat < (τ₁.glob.arrs "right").length := by
    rw [hlen₁, hb.lenRight]; omega
  refine WpD.seq_ok (.store rfl rfl (by rw [hi₁]; exact h0) hir rfl) fun τ₂ h₂ => ?_
  have hm₂ : Mem.of τ₂.glob = ((Mem.of σ.glob).redirect (σ.loc "i", false)
      ((Mem.of σ.glob).left FREE)).redirect (σ.loc "i", true) NIL := by
    rw [← h₂, Graph.of_store_right (by rw [hi₁]; exact h0) hir, hm₁, hi₁]
  have hlen₂ : ∀ b, (τ₂.glob.arrs b).length = (σ.glob.arrs b).length := by
    intro b; rw [← h₂, length_updArr_set, hlen₁]
  have hv₂ : τ₂.glob.vars = σ.glob.vars := by rw [← h₂]; exact hv₁
  have hloc₂ : τ₂.loc = τ.loc := by rw [← h₂]; exact hloc₁
  have hmr₂ : τ₂.glob.arrs "mreach" = σ.glob.arrs "mreach" := by
    rw [← h₂, arrs_updArr_ne (by decide)]; exact hmr₁
  have hi₂ : τ₂.loc "i" = σ.loc "i" := by rw [hloc₂, hi]
  have hl1' : (FREE : Int).toNat < (τ₂.glob.arrs "left").length := by
    rw [hlen₂, hb.lenLeft]; simp only [FREE]; omega
  refine .store rfl rfl (by decide) hl1' ?_
  have hm : Mem.of (τ₂.updArr "left" ((τ₂.glob.arrs "left").set (FREE : Int).toNat
      (τ₂.loc "i"))).glob = (Mem.of σ.glob).append (σ.loc "i") := by
    rw [Graph.of_store_left (by decide) hl1', hm₂, hi₂]
    rfl
  refine ⟨hb.of ?_ ?_ ?_ ?_, hm, ?_, ?_, ?_⟩
  · rw [hm]; exact Graph.WF.append hb.wf ⟨h0, hM⟩
  · rw [hm]
    intro x hx
    have : ((Mem.of σ.glob).append (σ.loc "i")).col = (Mem.of σ.glob).col := by simp [Mem.append]
    rw [this]
    exact hb.colOk x (by simpa [Mem.node, Mem.append] using hx)
  · simp [hv₂]
  · intro b; rw [length_updArr_set]; exact hlen₂ b
  · simp [hv₂]
  · rw [arrs_updArr_ne (by decide)]; exact hmr₂
  · intro y h1 h2; rw [loc_updArr, hloc₂]; exact hloc y h1 h2

end OnTheFlyGC

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/GraphLemmasFine.lean` -/

namespace OnTheFlyGC.Graph

open LHL LHL.Conc

attribute [local simp] white grey black

/-! ## Shading commutes with shading and redirecting -/

/-- Two memories with the same fields are equal. -/
theorem Mem.ext' {g h : Mem} (hM : g.M = h.M) (hR : g.R = h.R) (hl : g.left = h.left)
    (hr : g.right = h.right) (hc : ∀ x, g.col x = h.col x) : g = h := by
  cases g; cases h
  simp only at hM hR hl hr hc
  subst hM hR hl hr
  rw [funext hc]

@[simp] theorem Mem.left_shade {g : Mem} {a : Int} : (g.shade a).left = g.left := by
  unfold Mem.shade; split <;> rfl

@[simp] theorem Mem.right_shade {g : Mem} {a : Int} : (g.shade a).right = g.right := by
  unfold Mem.shade; split <;> rfl

theorem Mem.shade_shade {g : Mem} {a b : Int} : (g.shade a).shade b = (g.shade b).shade a := by
  refine Mem.ext' (by simp) (by simp) (by simp) (by simp) fun x => ?_
  simp only [Mem.col_shade]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases ha : g.col a = white <;>
    by_cases hb : g.col b = white <;> simp_all

theorem Mem.shade_redirect {g : Mem} {e : Edge} {t a : Int} :
    (g.redirect e t).shade a = (g.shade a).redirect e t := by
  refine Mem.ext' (by simp) (by simp) ?_ ?_ fun x => ?_
  · rw [Mem.left_shade]; simp only [Mem.redirect]; split <;> simp
  · rw [Mem.right_shade]; simp only [Mem.redirect]; split <;> simp
  · simp [Mem.col_shade]

/-- A path avoiding `C` avoids every `C'` contained in `C`. -/
theorem PropTo.mono {g : Mem} {C C' : Edge → Prop} (hC : ∀ e, C' e → C e) {y : Int}
    (h : PropTo g C y) : PropTo g C' y := by
  induction h with
  | first b hg hn hw => exact .first b hg (fun h' => hn (hC _ h')) hw
  | next b _ hn hw ih => exact .next b ih (fun h' => hn (hC _ h')) hw

namespace Fine

/-! ## Definitions -/

/-- The C-edges: the edges of black nodes, and the sides `b` of node `i` with
`done b` (shaded by the collector). -/
def CEdge (g : Mem) (i : Int) (done : Bool → Prop) (e : Edge) : Prop :=
  (g.node e.1 ∧ g.col e.1 = black) ∨ (e.1 = i ∧ done e.2)

def noSide : Bool → Prop := fun _ => False
def leftSide : Bool → Prop := fun b => b = false
def bothSides : Bool → Prop := fun _ => True

/-- P2a: every root is grey or black, and a propagation path avoiding `C` leads to
every white reachable node. -/
def P2a (g : Mem) (C : Edge → Prop) : Prop :=
  g.RootsShaded ∧ ∀ y, Reachable g y → g.col y = white → PropTo g C y

/-- P3a: an edge of `C` with a white target exists only while the mutator is
pending, and is then its last edge. -/
def P3a (g : Mem) (C : Edge → Prop) (pend : Bool) (last : Edge) : Prop :=
  ∀ e, C e → g.col (g.tgt e) = white → pend = true ∧ e = last

/-- P2a ∧ P3a, the C-edges those of black nodes and the sides `done` of `i`. -/
def Core (g : Mem) (i : Int) (done : Bool → Prop) (pend : Bool) (last : Edge) : Prop :=
  P2a g (CEdge g i done) ∧ P3a g (CEdge g i done) pend last

/-- Where the collector is in the marking cycle, for its node `i`. -/
inductive CPos
  /-- Outside C1. -/
  | scan
  /-- `col[i]` read grey, before C1.1. -/
  | grey
  /-- After C1.1, holding `m1 = m`. -/
  | m1 (m : Int)
  /-- After C1.2. -/
  | left
  /-- After C1.3, holding `m2 = m`. -/
  | m2 (m : Int)
  /-- After C1.4, before C1.5. -/
  | both

/-- The invariant of the marking cycle. -/
def Inv (g : Mem) (i : Int) (pend : Bool) (last : Edge) : CPos → Prop
  | .scan => Core g i noSide pend last
  | .grey => g.col i = grey ∧ Core g i noSide pend last
  | .m1 m => g.col i = grey ∧ Core (g.shade m) i leftSide pend last
  | .left => g.col i = grey ∧ Core g i leftSide pend last
  | .m2 m => g.col i = grey ∧ Core (g.shade m) i bothSides pend last
  | .both => g.col i = grey ∧ Core g i bothSides pend last

/-! ## Helpers -/

/-- Shading makes no node black, nor any black node lighter: the C-edges stay. -/
theorem CEdge.shade {g : Mem} {i a : Int} {d : Bool → Prop} {e : Edge} :
    CEdge (g.shade a) i d e ↔ CEdge g i d e := by
  have hb : (g.shade a).col e.1 = black ↔ g.col e.1 = black :=
    ⟨Mem.black_of_shade, fun h => by rw [Mem.col_shade_of_ne_white (by rw [h]; decide), h]⟩
  simp only [CEdge, Mem.node, Mem.M_shade, hb]

theorem CEdge.redirect {g : Mem} {i t : Int} {d : Bool → Prop} {e e' : Edge} :
    CEdge (g.redirect e' t) i d e ↔ CEdge g i d e := by
  simp only [CEdge, Mem.node, Mem.M_redirect, Mem.col_redirect]

/-! ## `Core` -/

/-- M2.1: shade the target of the last edge; the mutator is no longer pending. -/
theorem Core.M21 {g : Mem} {i : Int} {d : Bool → Prop} {last : Edge}
    (h : Core g i d true last) : Core (g.shade (g.tgt last)) i d false last := by
  obtain ⟨⟨hr, h2⟩, h3⟩ := h
  refine ⟨⟨RootsShaded.shade hr _, fun y hy hw => ?_⟩, fun e hC hw => ?_⟩
  · exact ((h2 y (reachable_shade.1 hy) (Mem.white_of_shade hw)).shade hw).mono
      fun _ h' => CEdge.shade.1 h'
  · rw [Mem.tgt_shade] at hw
    obtain ⟨-, rfl⟩ := h3 e (CEdge.shade.1 hC) (Mem.white_of_shade hw)
    exact absurd hw Mem.col_shade_self

/-- Corollary 1 with C-edges: with every root grey or black, every edge of a black
node in `C`, and no edge of `C` with a white target, a propagation path avoiding
`C` leads to every white reachable node. -/
theorem P2a.of_noCW {g : Mem} (hwf : g.WF) (hc : g.ColOk) (hr : g.RootsShaded)
    {C : Edge → Prop} (hno : ∀ e, C e → g.col (g.tgt e) ≠ white)
    (hCb : ∀ e, g.node e.1 → g.col e.1 = black → C e) :
    ∀ y, Reachable g y → g.col y = white → PropTo g C y := by
  intro y hy
  induction hy with
  | root hj => intro hw; exact absurd hw (hr _ hj)
  | @step j b hj ih =>
    intro hw
    have hnC : ¬ C (j, b) := fun hC => hno _ hC hw
    by_cases hjw : g.col j = white
    · exact .next b (ih hjw) hnC hw
    · rcases hc j (hj.node hwf) with h' | h' | h'
      · exact absurd h' hjw
      · exact .first b h' hnC hw
      · exact absurd hw (hno _ (hCb _ (hj.node hwf) h'))

/-- M2.2: redirect `e`, of a reachable node, towards a reachable `t`. -/
theorem Core.M22 {g : Mem} (hwf : g.WF) (hc : g.ColOk) {i : Int} {d : Bool → Prop}
    {last e : Edge} {t : Int} (hn : Reachable g e.1) (ht : Reachable g t)
    (h : Core g i d false last) : Core (g.redirect e t) i d true e := by
  obtain ⟨⟨hr, h2⟩, h3⟩ := h
  have h3' : P3a (g.redirect e t) (CEdge (g.redirect e t) i d) true e := by
    intro e' hC hw
    refine ⟨rfl, Classical.byContradiction fun hne => ?_⟩
    rw [Mem.tgt_redirect, ite_eq_right hne, Mem.col_redirect] at hw
    exact Bool.false_ne_true (h3 e' (CEdge.redirect.1 hC) hw).1
  refine ⟨⟨RootsShaded.redirect hr _ _, ?_⟩, h3'⟩
  by_cases hCe : CEdge g i d e
  · intro y hy hw
    rw [Mem.col_redirect] at hw
    refine (h2 y (Reachable.of_redirect ht hy) hw).transfer (by rwa [Mem.col_redirect]) ?_ ?_ ?_
    · intro n b _ hC _ _
      refine ⟨?_, fun h' => hC (CEdge.redirect.1 h')⟩
      rw [Mem.tgt_redirect, ite_eq_right]
      rintro rfl
      exact hC hCe
    · intro n _ hg _ _ _
      rwa [Mem.col_redirect]
    · intro n hn hn'
      rw [Mem.col_redirect] at hn'
      exact absurd hn hn'
  · refine P2a.of_noCW (WF.redirect hwf (ht.node hwf)) (ColOk.redirect hc _ _)
      (RootsShaded.redirect hr _ _) ?_ fun e' hn hb => .inl ⟨hn, hb⟩
    intro e' hC hw
    obtain ⟨-, rfl⟩ := h3' e' hC hw
    exact hCe (CEdge.redirect.1 hC)

/-- The mutator becoming pending without a change (M2.2 with an invalid choice). -/
theorem Core.skip {g : Mem} {i : Int} {d : Bool → Prop} {last : Edge}
    (h : Core g i d false last) : Core g i d true last :=
  ⟨h.1, fun e hC hw => ⟨rfl, (h.2 e hC hw).2⟩⟩

/-- C1.1a and C1.3a: shade the target of side `b` of `i`, which becomes a C-edge. -/
theorem Core.shadeSide {g : Mem} {i : Int} {d d' : Bool → Prop} {b : Bool} {pend : Bool}
    {last : Edge} (hd : ∀ b', d' b' ↔ d b' ∨ b' = b) (h : Core g i d pend last) :
    Core (g.shade (g.tgt (i, b))) i d' pend last := by
  obtain ⟨⟨hr, h2⟩, h3⟩ := h
  have hs : (g.shade (g.tgt (i, b))).col (g.tgt (i, b)) ≠ white := Mem.col_shade_self
  have hC' : ∀ e, CEdge (g.shade (g.tgt (i, b))) i d' e → CEdge g i d e ∨ e = (i, b) := by
    rintro ⟨n, s⟩ (⟨hn, hb⟩ | ⟨he, hd'⟩)
    · exact .inl (.inl ⟨by simpa [Mem.node] using hn, Mem.black_of_shade hb⟩)
    · rcases (hd s).1 hd' with hd'' | rfl
      · exact .inl (.inr ⟨he, hd''⟩)
      · exact .inr (by simp only at he; rw [he])
  refine ⟨⟨RootsShaded.shade hr _, fun y hy hw => ?_⟩, fun e hC hw => ?_⟩
  · refine (h2 y (reachable_shade.1 hy) (Mem.white_of_shade hw)).transfer hw ?_ ?_ ?_
    · intro n s _ hC _ hw'
      refine ⟨Mem.tgt_shade, fun h' => ?_⟩
      rcases hC' _ h' with h' | he
      · exact hC h'
      · rw [he] at hw'; exact hs hw'
    · intro n _ hg _ _ _
      rw [Mem.col_shade_of_ne_white (by rw [hg]; decide), hg]
    · intro n hn hn'
      rw [Mem.col_shade] at hn' ⊢; split <;> simp_all
  · rw [Mem.tgt_shade] at hw
    rcases hC' e hC with h' | rfl
    · exact h3 e h' (Mem.white_of_shade hw)
    · exact absurd hw hs

/-- C1.5: make the grey node `i`, both of whose sides are C-edges, black. -/
theorem Core.C15 {g : Mem} {i i' : Int} {pend : Bool} {last : Edge} (hi : g.node i)
    (hg : g.col i = grey) (h : Core g i bothSides pend last) :
    Core (g.setCol i black) i' noSide pend last := by
  obtain ⟨⟨hr, h2⟩, h3⟩ := h
  have hCC : ∀ e, CEdge (g.setCol i black) i' noSide e ↔ CEdge g i bothSides e := by
    rintro ⟨n, s⟩
    by_cases hn : n = i
    · subst hn; simp [CEdge, noSide, bothSides, Mem.node, hi.1, hi.2]
    · simp [CEdge, noSide, bothSides, Mem.node, hn]
  have hwi : ∀ x, (g.setCol i black).col x = white → x ≠ i ∧ g.col x = white := by
    intro x hx
    rw [Mem.col_setCol] at hx
    split at hx
    · simp at hx
    · exact ⟨by assumption, hx⟩
  refine ⟨⟨fun x hx => ?_, fun y hy hw => ?_⟩, fun e hC hw => ?_⟩
  · intro hx'
    exact hr x (by simpa [Mem.root] using hx) (hwi x hx').2
  · obtain ⟨hyi, hwy⟩ := hwi y hw
    refine (h2 y (reachable_setCol.1 hy) hwy).transfer hw ?_ ?_ ?_
    · intro n b _ hC _ _
      exact ⟨rfl, fun h' => hC ((hCC _).1 h')⟩
    · intro n b hgn hC _ _
      have hni : n ≠ i := by rintro rfl; exact hC (.inr ⟨rfl, trivial⟩)
      simpa [hni] using hgn
    · intro n hn hn'
      have hni : n ≠ i := by rintro rfl; rw [hg] at hn; exact absurd hn (by decide)
      simp [hni, hn] at hn'
  · rw [Mem.tgt_setCol] at hw
    exact h3 e ((hCC e).1 hC) (hwi _ hw).2

/-- The start of the marking cycle: roots shaded, no black node. -/
theorem Core.init {g : Mem} (hwf : g.WF) (hc : g.ColOk) (hr : g.RootsShaded)
    (hb : ∀ j, g.node j → g.col j ≠ black) (i : Int) (pend : Bool) (last : Edge) :
    Core g i noSide pend last := by
  have hno : ∀ e, ¬ CEdge g i noSide e := by
    rintro e (⟨hn, hb'⟩ | ⟨_, hf⟩)
    · exact hb _ hn hb'
    · exact hf
  exact ⟨⟨hr, P2a.of_noCW hwf hc hr (fun e hC => absurd hC (hno e))
    fun e hn hb' => absurd hb' (hb _ hn)⟩, fun e hC => absurd hC (hno e)⟩

/-- `Core` gives the paper's P2 and P3. -/
theorem Core.P2_P3 {g : Mem} {i : Int} {d : Bool → Prop} {pend : Bool} {last : Edge}
    (h : Core g i d pend last) : P2 g ∧ P3 g last :=
  ⟨fun y hy hw => (h.1.2 y hy hw).mono fun _ hf => hf.elim,
    fun e ⟨hn, hb, hw⟩ => (h.2 e (.inl ⟨hn, hb⟩) hw).2⟩

/-! ## `Inv`, step by step -/

theorem Inv.M21 {g : Mem} {i : Int} {last : Edge} {p : CPos} (h : Inv g i true last p) :
    Inv (g.shade (g.tgt last)) i false last p := by
  have hgr : ∀ x, g.col x = grey → (g.shade (g.tgt last)).col x = grey := fun x hx => by
    rw [Mem.col_shade_of_ne_white (by rw [hx]; decide), hx]
  have hsh : ∀ {d : Bool → Prop} {m : Int}, Core (g.shade m) i d true last →
      Core ((g.shade (g.tgt last)).shade m) i d false last := fun h' => by
    rw [Mem.shade_shade]; simpa only [Mem.tgt_shade] using Core.M21 h'
  cases p with
  | scan => exact Core.M21 h
  | grey => exact ⟨hgr _ h.1, Core.M21 h.2⟩
  | m1 m => exact ⟨hgr _ h.1, hsh h.2⟩
  | left => exact ⟨hgr _ h.1, Core.M21 h.2⟩
  | m2 m => exact ⟨hgr _ h.1, hsh h.2⟩
  | both => exact ⟨hgr _ h.1, Core.M21 h.2⟩

theorem Inv.M22 {g : Mem} (hwf : g.WF) (hc : g.ColOk) {i : Int} {last e : Edge} {t : Int}
    {p : CPos} (hn : Reachable g e.1) (ht : Reachable g t) (h : Inv g i false last p) :
    Inv (g.redirect e t) i true e p := by
  have hsh : ∀ {d : Bool → Prop} {m : Int}, Core (g.shade m) i d false last →
      Core ((g.redirect e t).shade m) i d true e := fun h' => by
    rw [Mem.shade_redirect]
    exact Core.M22 (WF.shade hwf) (ColOk.shade hc _) (reachable_shade.2 hn)
      (reachable_shade.2 ht) h'
  cases p with
  | scan => exact Core.M22 hwf hc hn ht h
  | grey => exact ⟨by rw [Mem.col_redirect]; exact h.1, Core.M22 hwf hc hn ht h.2⟩
  | m1 m => exact ⟨by rw [Mem.col_redirect]; exact h.1, hsh h.2⟩
  | left => exact ⟨by rw [Mem.col_redirect]; exact h.1, Core.M22 hwf hc hn ht h.2⟩
  | m2 m => exact ⟨by rw [Mem.col_redirect]; exact h.1, hsh h.2⟩
  | both => exact ⟨by rw [Mem.col_redirect]; exact h.1, Core.M22 hwf hc hn ht h.2⟩

theorem Inv.M22_skip {g : Mem} {i : Int} {last : Edge} {p : CPos} (h : Inv g i false last p) :
    Inv g i true last p := by
  cases p with
  | scan => exact Core.skip h
  | grey | left | both => exact ⟨h.1, Core.skip h.2⟩
  | m1 m | m2 m => exact ⟨h.1, Core.skip h.2⟩

/-- The collector's `c := col[i]`, read grey. (Read otherwise, nothing changes.) -/
theorem Inv.read {g : Mem} {i : Int} {pend : Bool} {last : Edge} (h : Inv g i pend last .scan)
    (hg : g.col i = grey) : Inv g i pend last .grey :=
  ⟨hg, h⟩

/-- C1.1: `m1 := left[i]`. -/
theorem Inv.C11 {g : Mem} {i : Int} {pend : Bool} {last : Edge} (h : Inv g i pend last .grey) :
    Inv g i pend last (.m1 (g.left i)) :=
  ⟨h.1, Core.shadeSide (b := false) (fun b' => by simp [leftSide, noSide]) h.2⟩

/-- C1.2: shade `m1`. -/
theorem Inv.C12 {g : Mem} {i m : Int} {pend : Bool} {last : Edge}
    (h : Inv g i pend last (.m1 m)) : Inv (g.shade m) i pend last .left :=
  ⟨by rw [Mem.col_shade_of_ne_white (by rw [h.1]; decide), h.1], h.2⟩

/-- C1.3: `m2 := right[i]`. -/
theorem Inv.C13 {g : Mem} {i : Int} {pend : Bool} {last : Edge} (h : Inv g i pend last .left) :
    Inv g i pend last (.m2 (g.right i)) :=
  ⟨h.1, Core.shadeSide (b := true) (fun b' => by cases b' <;> simp [leftSide, bothSides]) h.2⟩

/-- C1.4: shade `m2`. -/
theorem Inv.C14 {g : Mem} {i m : Int} {pend : Bool} {last : Edge}
    (h : Inv g i pend last (.m2 m)) : Inv (g.shade m) i pend last .both :=
  ⟨by rw [Mem.col_shade_of_ne_white (by rw [h.1]; decide), h.1], h.2⟩

/-- C1.5: make node `i` black. -/
theorem Inv.C15 {g : Mem} {i i' : Int} {pend : Bool} {last : Edge} (hi : g.node i)
    (h : Inv g i pend last .both) : Inv (g.setCol i black) i' pend last .scan :=
  Core.C15 hi h.1 h.2

/-- Outside C1 the invariant does not depend on `i`. -/
theorem Inv.scan_index {g : Mem} {i i' : Int} {pend : Bool} {last : Edge}
    (h : Inv g i pend last .scan) : Inv g i' pend last .scan := by
  have hC : CEdge g i noSide = CEdge g i' noSide :=
    funext fun _ => propext (by simp [CEdge, noSide])
  simp only [Inv, Core] at h ⊢
  rwa [← hC]

theorem Inv.init {g : Mem} (hwf : g.WF) (hc : g.ColOk) (hr : g.RootsShaded)
    (hb : ∀ j, g.node j → g.col j ≠ black) (i : Int) (pend : Bool) (last : Edge) :
    Inv g i pend last .scan :=
  Core.init hwf hc hr hb i pend last

theorem Inv.noWhiteReach {g : Mem} {i : Int} {pend : Bool} {last : Edge}
    (h : Inv g i pend last .scan) (hg : g.NoGrey) : g.NoWhiteReach :=
  NoWhiteReach.of_P2 (Core.P2_P3 h).1 hg

/-- A white reachable node means a grey node, at every position: what the scan's
argument needs when the mutator shades a white node. -/
theorem Inv.exists_grey {g : Mem} {i : Int} {pend : Bool} {last : Edge} {p : CPos}
    (h : Inv g i pend last p) {x : Int} (hx : Reachable g x) (hw : g.col x = white) :
    ∃ n, g.col n = grey := by
  cases p with
  | scan => exact (h.1.2 x hx hw).exists_grey
  | grey | left | both => exact ⟨i, h.1⟩
  | m1 m | m2 m => exact ⟨i, h.1⟩

end Fine

end OnTheFlyGC.Graph

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/CoarseRGMut.lean`: the declarations the fine proof reuses -/

namespace OnTheFlyGC.CoarseRG

open LHL LHL.Conc LHL.Conc.RG LHL.WP
open Graph (Mem Reachable P2 P3 Edge cellN)

/-- The mutator's previously redirected edge `(pn, ps)`, left if `ps = 0`. -/
def last (ℓ : Var → Int) : Edge := (ℓ "pn", decide (ℓ "ps" ≠ 0))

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

end OnTheFlyGC.CoarseRG

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/FineRGDefs.lean` -/

namespace OnTheFlyGC.FineRG

open LHL LHL.Conc LHL.Conc.RG
open Graph (Mem Reachable Edge)

/-- The ghost: the mutator's last redirected edge, and whether it is
    pending. -/
abbrev Gh := Edge × Bool

/-- What both threads keep, on the shared state: `Base`, and the last
    edge's source reachable. -/
def Inv (g : Gh) (γ : GlobalState) : Prop := Base γ ∧ Reachable (Mem.of γ) g.1.1

/-- `Inv` on a thread's view. -/
def I : GAssn Gh := fun g σ => Inv g σ.glob

/-- The mutator's actions on memory and ghost: M2.1, M2.2, or an M2.2 that
    does nothing. -/
def MutAct (m : Mem) (g : Gh) (m' : Mem) (g' : Gh) : Prop :=
  (g.2 = true ∧ m' = m.shade (m.tgt g.1) ∧ g' = (g.1, false)) ∨
    (g.2 = false ∧ ∃ e t, Reachable m e.1 ∧ Reachable m t ∧ m' = m.redirect e t ∧ g' = (e, true)) ∨
    (g.2 = false ∧ m' = m ∧ g' = (g.1, true))

/-- The mutator's guarantee, the collector's rely. -/
def Gm : Act Gh := fun g γ g' γ' =>
  MutAct (Mem.of γ) g (Mem.of γ') g' ∧ γ'.arrs "creach" = γ.arrs "creach" ∧
    γ'.vars "M" = γ.vars "M" ∧ γ'.vars "R" = γ.vars "R" ∧ (Inv g γ → Inv g' γ')

/-- The collector's guarantee, the mutator's rely. -/
def Gc : Act Gh := fun g γ g' γ' =>
  g' = g ∧ (∀ x, Reachable (Mem.of γ) x → Reachable (Mem.of γ') x) ∧
    γ'.arrs "mreach" = γ.arrs "mreach" ∧ γ'.vars "M" = γ.vars "M" ∧ γ'.vars "R" = γ.vars "R" ∧
    (Inv g γ → Inv g' γ')

/-- The mutator's precondition: the invariant, its initialisation to come. -/
def MutPre : GAssn Gh := fun g σ => I g σ ∧ g = ((NIL, false), false)

/-- The collector's precondition and loop invariant: the invariant, no
    node black. -/
def ColPre : GAssn Gh := fun g σ => I g σ ∧ NoBlack (Mem.of σ.glob)

/-- After shading the roots. -/
def Shaded : GAssn Gh := fun g σ =>
  I g σ ∧ NoBlack (Mem.of σ.glob) ∧ (Mem.of σ.glob).RootsShaded

/-- After the marking cycle: the target state. -/
def Marked : GAssn Gh := fun g σ =>
  I g σ ∧ (Mem.of σ.glob).NoGrey ∧ (Mem.of σ.glob).NoWhiteReach

/-- Nothing: the post of a thread that never ends. -/
def Never : GAssn Gh := fun _ _ => False

/-- The guarantee `Gc` for a step that keeps the ghost, `M`, `R`,
    `mreach`, reachability and `Base`. -/
theorem Gc.intro {g : Gh} {γ γ' : GlobalState} (hb : Base γ')
    (hreach : ∀ x, Reachable (Mem.of γ) x → Reachable (Mem.of γ') x)
    (hm : γ'.arrs "mreach" = γ.arrs "mreach") (hM : γ'.vars "M" = γ.vars "M")
    (hR : γ'.vars "R" = γ.vars "R") : Gc g γ g γ' :=
  ⟨rfl, hreach, hm, hM, hR, fun h => ⟨hb, hreach _ h.2⟩⟩

end OnTheFlyGC.FineRG

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/FineRGMut.lean` -/

namespace OnTheFlyGC.FineRG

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

end OnTheFlyGC.FineRG

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/FineRGShade.lean` -/

namespace OnTheFlyGC.FineRG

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

end OnTheFlyGC.FineRG

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/FineRGMark.lean` -/

namespace OnTheFlyGC.FineRG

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

end OnTheFlyGC.FineRG

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/FineRGApp.lean` -/

namespace OnTheFlyGC.FineRG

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

end OnTheFlyGC.FineRG

/-! ## From `concurrency/LHLConc/Programs/OnTheFlyGC/FineRG.lean` -/

namespace OnTheFlyGC.FineRG

open LHL LHL.Conc LHL.Conc.RG
open Graph (Mem Reachable Edge)

/-- The collector: its three phases, forever. -/
theorem collector_rg {F : ProcTable} {Γ : RGTable Gh} :
    Triple F Γ Gm Gc ColPre collectorFine Never (fun _ => Never) :=
  Triple.whileDo (P₁ := ColPre) colPre_stable (fun _ _ hp => ⟨true, rfl, fun _ => hp, nofun⟩)
    (Triple.seq shade_rg (Triple.seq mark_rg app_rg))

/-- The entry precondition gives both threads' preconditions. -/
theorem pre_threads {σ : State} (hpre : pre σ) (hlen : Lens σ.glob) :
    MutPre ((NIL, false), false) σ ∧ ColPre ((NIL, false), false) σ := by
  have hb := base_of_pre hpre hlen
  have hr : Reachable (Mem.of σ.glob) NIL := by
    have := hpre.1
    exact .root ⟨by decide, by simp only [Mem.of_R, NIL]; exact Int.lt_of_lt_of_le (by decide) this⟩
  exact ⟨⟨⟨hb, hr⟩, rfl⟩, ⟨hb, hr⟩, noBlack_of_pre hpre⟩

/-- The program: the mutator beside the collector, with no environment. -/
theorem main_rg {F : ProcTable} {Γ : RGTable Gh} {R : Option Int → GAssn Gh} :
    Triple F Γ ⊥ ⊤ (fun g σ => pre σ ∧ Lens σ.glob ∧ g = ((NIL, false), false))
      (mutatorFine ∥ collectorFine) (fun _ _ => True) R :=
  Triple.par (R₁ := Gc) (G₁ := Gm) (R₂ := Gm) (G₂ := Gc) mutator_rg collector_rg
    (fun _ _ _ _ h _ => h) (fun _ _ _ _ h _ => h) (Act.bot_sup_le (Act.le_refl _))
    (Act.bot_sup_le (Act.le_refl _)) (Act.le_top _) Stable.bot
    (fun _ _ ⟨hpre, hlen, hg⟩ => hg ▸ pre_threads hpre hlen) (fun _ _ _ h _ => h.elim)

/-- **The fine-grained collector beside the fine-grained mutator is
    safe**: from every entry state the specification admits, no
    interleaving faults. -/
theorem gcFine_holds : CHolds spec gcFine :=
  Triple.cholds (Rl := ⊥) (Gu := ⊤) Valid.empty
    (fun _ g σ => pre σ ∧ Lens σ.glob ∧ g = ((NIL, false), false))
    (fun _ he hpre => ⟨_, hpre, lens_of_entry he, rfl⟩) (fun _ _ _ => main_rg)

end OnTheFlyGC.FineRG

open LHL.Conc LHL.Conc.RG LHL.Conc.Programs.OnTheFlyGC LHL.Task.OnTheFlyGC LHL.Task.OnTheFlyGC.FineRG in
theorem gcFine_ok :
    LHL.Conc.RG.ProgramProvable LHL.Conc.Programs.OnTheFlyGC.spec LHL.Conc.Programs.OnTheFlyGC.gcFine := by
  refine ⟨(Int × Bool) × Bool, RGTable.empty, ⊥, ⊤,
    fun _ g σ => pre σ ∧ Lens σ.glob ∧ g = ((NIL, false), false),
    Valid.empty, fun _ he hpre => ⟨_, hpre, lens_of_entry he, rfl⟩, fun _ _ _ => main_rg⟩

-- !task @end

end LHL.Task
