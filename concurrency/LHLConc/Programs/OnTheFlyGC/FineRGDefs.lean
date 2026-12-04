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
  The rely-guarantee annotations of the fine-grained solution (§6), on the
  pattern of `CoarseRGDefs.lean`.  Ported from Leanified's
  `FineRGDefs.lean`.

  ## Ghost

  The mutator's last redirected edge and whether it is pending (between
  an M2.2 and the next M2.1): `Gh := Edge × Bool`, `((NIL, left), false)`
  before its initialisation, `((NIL, left), true)` after it.  The
  collector's marking assertions are `Graph.Fine.Inv`
  (`GraphLemmasFine.lean`) at its position in C1, for the ghost's edge and
  flag; since `Inv.M21`, `Inv.M22` and `Inv.M22_skip` hold at every
  position, the mutator's guarantee need not know where the collector is.

  ## Relations (over the shared state only)

  - `Inv`: `Base`, and the last edge's source reachable.
  - The mutator's guarantee `Gm` (`MutAct`): M2.1 (pending: shade the last
    edge's target, no longer pending), M2.2 (not pending: redirect an edge
    of a reachable node towards a reachable node, which becomes the last
    edge, pending), or an M2.2 that does nothing (not pending: pending,
    the memory unchanged); `M`, `R`, `creach` stay; `Inv` kept.
  - The collector's guarantee `Gc`: as in the coarse-grained proof, the
    ghost stays, no reachable node becomes unreachable, `M`, `R`, `mreach`
    stay, `Inv` kept.
-/
import LHLConc.Programs.OnTheFlyGC.Facts
import LHLConc.Programs.OnTheFlyGC.GraphLemmasFine

namespace LHL.Conc.Programs.OnTheFlyGC.FineRG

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

end LHL.Conc.Programs.OnTheFlyGC.FineRG
