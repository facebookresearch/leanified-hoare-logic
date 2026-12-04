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
Ported unchanged from Leanified's `GraphLemmasFine.lean`.

The graph facts the proof of the fine-grained solution (§6) rests on: an
invariant of the marking cycle, over `Graph.Mem`, and its preservation by each
atomic step of `OnTheFlyGC.mutatorFine` and `OnTheFlyGC.collectorFine`'s `C1Fine`:
M2.1, M2.2, C1.1 … C1.5 and the collector's reading of `col[i]`. The real
C1.1 … C1.5 are treated, each its own step; the paper's reduction of them to
C1.1a and C1.3a (the commutation argument) is not used.

## Positions

The invariant is parametrised by the positions of the two threads, not by a
ghost set.

- The mutator: `pend`, whether it is between an M2.2 and the next M2.1 (also
  before its first M2.1, Note 5, and after an M2.2 whose choice was invalid and
  did nothing), and `last`, its previously redirected edge `(pn, ps)`.
- The collector: the node `i` it examines and `CPos`, where it is in that
  examination: `scan` (outside C1), `grey` (read `col[i] = grey`, before C1.1),
  `m1 m` (after C1.1, holding `m1 = m`), `left` (after C1.2), `m2 m` (after
  C1.3, holding `m2 = m`), `both` (after C1.4, before C1.5).

## C-edges without a ghost set

Nodes become black only by C1.5, and none is black when the marking cycle
starts, so the paper's C-edges are the edges of black nodes and the sides of
node `i` that the collector has shaded: `(i, left)` from C1.2 on, `(i, right)`
from C1.4 on (`CEdge g i done`, `done` the shaded sides). A side becomes a
C-edge at its shading, not its reading: from C1.1 on, `(i, left)` would be a
C-edge whose target `m1` is white and not yet shaded, with the mutator not
pending, against P3a.

## The invariant (`Inv g i pend last p`)

`Core g i done pend last` is the paper's P2a ∧ P3a for the C-edges
`CEdge g i done`:

- `P2a`: every root is grey or black, and a propagation path avoiding the
  C-edges leads to every white reachable node (the paper's P2a).
- `P3a`: a C-edge with a white target exists only while the mutator is
  pending, and is then `last`. Since every edge of a black node is a C-edge, a
  black-to-white edge is a C-edge with a white target, so this is the paper's
  P3a with `pr(E)` read as "E is a C-edge with a white target".

`Inv` per collector position:

- `scan`: `Core g i noSide`.
- `grey`, `left`, `both`: node `i` is grey, and `Core g` with no side, the
  left side, both sides done.
- `m1 m`: node `i` is grey, and `Core (g.shade m) i leftSide`: the invariant
  holds of the memory in which C1.2's shading of `m` is already done.
  Likewise `m2 m` with `g.shade m` and both sides.

## Departures from the paper, and why

1. No ghost set: C-edges are read off the colours and the collector's position
   (above). The C-edges then change at C1.2 and C1.4, and their black part at
   C1.5, where `(i, left)` and `(i, right)` were C-edges already.
2. The windows between C1.1 and C1.2, and between C1.3 and C1.4. The mutator may
   redirect `(i, left)` after C1.1 towards a white `t`; after C1.2 that edge is
   a C-edge, so a path to `t` through it no longer counts, and P2a needs a path
   the current state does not show (one that existed before the redirect).
   Evaluating the invariant on `g.shade m` in the window states exactly what
   C1.2 needs. Unfolded, for `m1 m`: every white reachable node other than `m`
   has a propagation path, in the memory with `m` shaded, avoiding the C-edges
   and `(i, left)`; and a C-edge, `(i, left)` included, whose target is white
   and not `m` exists only while the mutator is pending, and is then `last`
   (for `(i, left)`: if `left[i]` is white and not `m`, the mutator redirected
   it after C1.1 and has not shaded since). It is a predicate on the current
   state and positions, preserved step by step; what makes the mutator's steps
   preserve it is that shading `m` commutes, as a function on memories, with
   shading and redirecting (`Mem.shade_shade`, `Mem.shade_redirect`), two
   proved equations. No commutation of program steps is assumed. In the
   windows the invariant says nothing of P2 and P3 of the current memory; the
   marking cycle needs them only at `scan` (`Core.P2_P3`).
3. "Node `i` is grey" from the reading of `col[i]` to C1.5: C1.5 needs it, and
   no mutator step changes a grey node.

## The lemmas

On `Core`: `Core.M21`, `Core.M22`, `Core.skip`, `Core.shadeSide` (C1.1a and
C1.3a's argument), `Core.C15`, `Core.init`, `Core.P2_P3`.

On `Inv`, one per step: `Inv.M21`, `Inv.M22`, `Inv.M22_skip` (an invalid
choice), `Inv.read` (`c := col[i]` read grey), `Inv.C11` … `Inv.C15`,
`Inv.scan_index` (`i := (i + 1) mod M` and the other collector-local steps
outside C1 leave `scan` as it is), `Inv.init` (the start of the marking cycle),
`Inv.noWhiteReach` (no grey node at `scan` means no white reachable node),
`Inv.exists_grey` (a white reachable node means a grey node).

Helpers: `Mem.shade_shade`, `Mem.shade_redirect` (with `Mem.ext'`,
`Mem.left_shade`, `Mem.right_shade`), `PropTo.mono`, `CEdge.shade`,
`CEdge.redirect`, and `P2a.of_noCW`, Corollary 1 with C-edges.
-/

import LHLConc.Programs.OnTheFlyGC.GraphLemmas

namespace LHL.Conc.Programs.OnTheFlyGC.Graph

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

end LHL.Conc.Programs.OnTheFlyGC.Graph
