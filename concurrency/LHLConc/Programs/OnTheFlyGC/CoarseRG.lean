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
  The coarse-grained solution of §5 is safe, in rely-guarantee
  (`gcCoarse_holds : CHolds spec gcCoarse`), through the rules of
  `LHLConc/RG/` and the closed-system theorem `Triple.cholds`.  Ported
  from Leanified's `CoarseRG.lean` (`gcCoarseRG_safe`).

  The annotations are in `CoarseRGDefs.lean`; the threads' triples in
  `CoarseRGMut.lean` (the mutator) and `CoarseRGShade.lean`,
  `CoarseRGMark.lean`, `CoarseRGApp.lean` (the collector's three phases).
  Here: the collector's loop over its phases, the two threads in parallel
  (`Triple.par`, each relying on the other's guarantee), and the closed
  system.  `Triple.cholds` hands the entry-state facts to the
  precondition, so the arrays' sizes (`lens_of_entry`) need no detour
  through a strengthened specification as in Leanified.
-/
import LHLConc.Programs.OnTheFlyGC.CoarseRGMut
import LHLConc.Programs.OnTheFlyGC.CoarseRGShade
import LHLConc.Programs.OnTheFlyGC.CoarseRGMark
import LHLConc.Programs.OnTheFlyGC.CoarseRGApp

namespace LHL.Conc.Programs.OnTheFlyGC.CoarseRG

open LHL LHL.Conc LHL.Conc.RG
open Graph (Mem Reachable Edge)

/-- The collector: its three phases, forever. -/
theorem collector_rg {F : ProcTable} {Γ : RGTable Gh} :
    Triple F Γ Gm Gc ColPre collectorCoarse Never (fun _ => Never) :=
  Triple.whileDo (P₁ := ColPre) colPre_stable (fun _ _ hp => ⟨true, rfl, fun _ => hp, nofun⟩)
    (Triple.seq shade_rg (Triple.seq mark_rg app_rg))

/-- The entry precondition gives both threads' preconditions. -/
theorem pre_threads {σ : State} (hpre : pre σ) (hlen : Lens σ.glob) :
    MutPre (NIL, false) σ ∧ ColPre (NIL, false) σ := by
  have hb := base_of_pre hpre hlen
  have hr : Reachable (Mem.of σ.glob) NIL := by
    have := hpre.1
    exact .root ⟨by decide, by simp only [Mem.of_R, NIL]; exact Int.lt_of_lt_of_le (by decide) this⟩
  exact ⟨⟨⟨hb, hr⟩, rfl⟩, ⟨hb, hr⟩, noBlack_of_pre hpre⟩

/-- The program: the mutator beside the collector, with no environment. -/
theorem main_rg {F : ProcTable} {Γ : RGTable Gh} {R : Option Int → GAssn Gh} :
    Triple F Γ ⊥ ⊤ (fun g σ => pre σ ∧ Lens σ.glob ∧ g = (NIL, false))
      (mutatorCoarse ∥ collectorCoarse) (fun _ _ => True) R :=
  Triple.par (R₁ := Gc) (G₁ := Gm) (R₂ := Gm) (G₂ := Gc) mutator_rg collector_rg
    (fun _ _ _ _ h _ => h) (fun _ _ _ _ h _ => h) (Act.bot_sup_le (Act.le_refl _))
    (Act.bot_sup_le (Act.le_refl _)) (Act.le_top _) Stable.bot
    (fun _ _ ⟨hpre, hlen, hg⟩ => hg ▸ pre_threads hpre hlen) (fun _ _ _ h _ => h.elim)

/-- **The coarse-grained collector beside the coarse-grained mutator is
    safe**: from every entry state the specification admits, no
    interleaving faults. -/
theorem gcCoarse_holds : CHolds spec gcCoarse :=
  Triple.cholds (Rl := ⊥) (Gu := ⊤) Valid.empty
    (fun _ g σ => pre σ ∧ Lens σ.glob ∧ g = (NIL, false))
    (fun _ he hpre => ⟨_, hpre, lens_of_entry he, rfl⟩) (fun _ _ _ => main_rg)

end LHL.Conc.Programs.OnTheFlyGC.CoarseRG
