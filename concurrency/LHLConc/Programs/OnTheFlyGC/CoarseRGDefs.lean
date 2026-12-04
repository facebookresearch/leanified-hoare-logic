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
  The rely-guarantee annotations of the coarse-grained solution (§5): the
  ghost, the invariant both threads keep, each thread's guarantee (the
  other's rely), and the threads' preconditions and the collector's phase
  boundaries.  Ported from Leanified's `CoarseRGDefs.lean`.

  ## Ghost

  The mutator's last redirected edge (`Gh := Edge`), `(NIL, left)` before
  its first M2.  It is what P3 speaks of, and the collector's assertions
  read it from the ghost rather than from the mutator's locals
  `(pn, ps)`, which the mutator's own assertions tie to it once its
  initialisation has run.

  ## Relations (over the shared state only)

  - `Inv`: `Base` (the memory well formed, colours valid, arrays of `M`
    cells) and the last edge's source reachable.
  - The mutator's guarantee `Gm`: the memory changes only as M2 changes it
    (`M2Mem`: shade the last edge's target, then possibly redirect an edge
    of a reachable node towards a reachable node, which becomes the last
    edge), `M`, `R` and the collector's scratch array `creach` stay, and
    `Inv` is kept.
  - The collector's guarantee `Gc`: the ghost stays, no reachable node
    becomes unreachable, `M`, `R` and the mutator's scratch array `mreach`
    stay, and `Inv` is kept.

  The release's actions read the shared state only, so neither relation
  needs to say that the other thread's locals stay (Leanified's `merge`
  views have no counterpart).
-/
import LHLConc.Programs.OnTheFlyGC.Facts

namespace LHL.Conc.Programs.OnTheFlyGC.CoarseRG

open LHL LHL.Conc LHL.Conc.RG
open Graph (Mem Reachable P2 P3 Edge)

/-- The ghost: the mutator's last redirected edge. -/
abbrev Gh := Edge

/-- What both threads keep, on the shared state: `Base`, and the last
    edge's source reachable. -/
def Inv (g : Gh) (γ : GlobalState) : Prop := Base γ ∧ Reachable (Mem.of γ) g.1

/-- `Inv` on a thread's view. -/
def I : GAssn Gh := fun g σ => Inv g σ.glob

/-- M2 on memories, from `m` with last edge `last` to `m'` with last edge
    `last'`: shade the last edge's target; then either nothing more, or
    redirect an edge `e` of a reachable node towards a reachable node `t`,
    `e` becoming the last edge. -/
def M2Mem (m : Mem) (last : Edge) (m' : Mem) (last' : Edge) : Prop :=
  (m' = m.shade (m.tgt last) ∧ last' = last) ∨
    ∃ e t, Reachable m e.1 ∧ Reachable m t ∧ m' = (m.shade (m.tgt last)).redirect e t ∧ last' = e

/-- The mutator's guarantee, the collector's rely. -/
def Gm : Act Gh := fun g γ g' γ' =>
  M2Mem (Mem.of γ) g (Mem.of γ') g' ∧ γ'.arrs "creach" = γ.arrs "creach" ∧
    γ'.vars "M" = γ.vars "M" ∧ γ'.vars "R" = γ.vars "R" ∧ (Inv g γ → Inv g' γ')

/-- The collector's guarantee, the mutator's rely. -/
def Gc : Act Gh := fun g γ g' γ' =>
  g' = g ∧ (∀ x, Reachable (Mem.of γ) x → Reachable (Mem.of γ') x) ∧
    γ'.arrs "mreach" = γ.arrs "mreach" ∧ γ'.vars "M" = γ.vars "M" ∧ γ'.vars "R" = γ.vars "R" ∧
    (Inv g γ → Inv g' γ')

/-- The mutator's precondition: the invariant, its last edge not yet set. -/
def MutPre : GAssn Gh := fun g σ => I g σ ∧ g = (NIL, false)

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

end LHL.Conc.Programs.OnTheFlyGC.CoarseRG
