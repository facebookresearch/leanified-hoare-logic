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
  The fine-grained solution of §6 is safe, in rely-guarantee
  (`gcFine_holds : CHolds spec gcFine`), on the pattern of `CoarseRG.lean`.
  Ported from Leanified's `FineRG.lean` (`gcFineRG_safe`).

  The annotations are in `FineRGDefs.lean`; the threads' triples in
  `FineRGMut.lean` (M2.1 and M2.2 as two atomic steps) and
  `FineRGShade.lean`, `FineRGMark.lean` (C1.1 … C1.5, each its own step),
  `FineRGApp.lean`.  Here: the collector's loop, `Triple.par`, and
  `Triple.cholds`.
-/
import LHLConc.Programs.OnTheFlyGC.FineRGMut
import LHLConc.Programs.OnTheFlyGC.FineRGShade
import LHLConc.Programs.OnTheFlyGC.FineRGMark
import LHLConc.Programs.OnTheFlyGC.FineRGApp

namespace LHL.Conc.Programs.OnTheFlyGC.FineRG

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

end LHL.Conc.Programs.OnTheFlyGC.FineRG
