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
  The graph the collector works on, and the relations of the paper's
  proof, stated over an abstract memory (`Mem`): the number of nodes `M`,
  the number of roots `R`, the successor functions and the colours.
  `Mem.of γ` reads it off the shared state (`OnTheFlyGC.lean`'s globals
  `M`, `R` and arrays `left`, `right`, `col`).

  - `Reachable g j`: `j` is reachable from a root (§1).
  - `PropTo g C j`: a propagation path (§5) leads to `j`, using no edge
    of `C`.
  - `BW g e`: `e` leads from a black node to a white one.
  - `P1`, `P2`, `P3`: the invariants of §§4–5.  §6's `P2a` and `P3a` are
    in `GraphLemmasFine.lean`.

  Edges are `(node, side)`, `false` the left-hand edge and `true` the
  right-hand one.

  Ported from Leanified's `Conc/Examples/Classics/OnTheFlyGC/Graph.lean`;
  the only change is that `Mem.of` reads a `GlobalState` (the release
  keeps the shared state apart from a thread's locals).
-/
import LHLConc.Programs.OnTheFlyGC

namespace LHL.Conc.Programs.OnTheFlyGC.Graph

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

end LHL.Conc.Programs.OnTheFlyGC.Graph
