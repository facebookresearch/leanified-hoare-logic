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
  Hoare examples outside the hoare arm (untrusted): they use
  `LHL/Hoare/HoareSoundAndComplete.lean`, the metatheory.

  * `fact_holds`, `factMain_holds`, `arrayMax_holds`, `write32_holds`,
    `bytesProg_holds`, `clampProg_holds`: the reference proofs of
    `LHL/Examples/Hoare.lean` turned into `ProcHolds`/`Holds` by soundness
    (`procHolds_of_specs`, `holds_of_programProvable`).
  * Mixing methods, where a `Safe` proof stands in for a derivation:
    `clampProg_holds_lib` (`main` by Hoare, `clamp`'s contract from the
    semantic proof `LHL.Examples.clamp_holds`, as `lib`), and
    `counterProg_holds` (`incr` is called without a contract: `call_exact`
    under `specContractsExact`).
-/

import LHL.Hoare.HoareSoundAndComplete
import LHL.Examples.Hoare
import LHL.Examples.Proofs

namespace LHL.Hoare.MixedExamples

open LHL LHL.Examples LHL.Hoare.Examples

/-! ## The reference proofs, as specifications that hold -/

theorem fact_holds : ProcHolds factSpec factProg.table "fact" :=
  procHolds_of_specs fact_body "fact" factSpec rfl

theorem factMain_holds : Holds factMainSpec factProg :=
  holds_of_programProvable factMain_provable

theorem arrayMax_holds : Holds arrayMaxSpec arrayMax :=
  holds_of_programProvable arrayMax_provable

theorem write32_holds : ProcHolds write32Spec bytesProg.table "write32" :=
  ⟨write32, rfl, fun i _ hpre =>
    sound write32_valid (write32_derivable _ i.1 i.2 hpre) _ rfl⟩

theorem bytesProg_holds : Holds bytesSpec bytesProg :=
  holds_of_programProvable bytesProg_provable

theorem clampProg_holds : Holds clampMainSpec clampProg :=
  holds_of_programProvable clampProg_provable

/-! ## Mixing methods -/

/-- Mixing methods: `clamp`'s contract comes from the semantic proof
    `LHL.Examples.clamp_holds` (as `lib`), `main` is derived by Hoare. -/
theorem clampProg_holds_lib : Holds clampMainSpec clampProg :=
  holds_of_specs_lib (lib := clampSpecs) (specs := [])
    (fun q s hs => by
      simp only [clampSpecs, specOf] at hs
      split at hs
      · next hq => cases hs; subst hq; exact LHL.Examples.clamp_holds
      · cases hs)
    (fun _ _ hs => nomatch hs)
    ⟨_, rfl, fun σ₀ _ _ => clampMain_derivable _ rfl σ₀⟩

/-! ## A procedure without a contract: `incr` in `counterProg` -/

/-- `counterProg` calls `incr` without giving it a contract: under
    `specContractsExact _ []` it keeps its exact contract, and
    `call_exact` asks for the safety of its body, here obtained by
    `sound_discharged` on a derivation of the body under the same
    (discharged) table. -/
theorem counterProg_holds : Holds counterSpec counterProg := by
  have hΓ : Discharged counterProg.table (specContractsExact counterProg.table []) := by
    intro p proc i hp hpre
    rw [specContractsExact_none rfl] at hpre ⊢
    exact .inr (exact_holds hp hpre)
  have hincr : ∀ σ : State, Safe counterProg.table incr.body (calleeEntry σ.glob incr [])
      (fun e => e.state.glob.vars "g" = σ.glob.vars "g" + 1) := fun σ =>
    sound_discharged hΓ (.gassign fun τ hτ => ⟨τ.glob.vars "g" + 1, rfl, by
      subst τ; simp [State.updGVar, upd, Exit.state, calleeEntry]⟩) _ rfl
  have hcall : ∀ k : Int, HoareP counterProg.table (specContractsExact counterProg.table [])
      (fun σ => σ.glob.vars "g" = k) (CALL "incr" [])
      (SeqPost (fun σ => σ.glob.vars "g" = k + 1) fun _ => False) := by
    intro k
    refine call_exact (specContractsExact_none rfl) fun σ hσ => ⟨[], incr, rfl, rfl, fun o ho => ?_⟩
    obtain ⟨e, he, hq⟩ := hincr σ o ho
    exact ⟨e, he, by simp [SeqPost, afterCall, hq, hσ]⟩
  refine holds_of_hoare_discharged hΓ ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  refine .seq (R := fun _ => True) (.havocG fun _ _ _ => trivial) ?_
  refine .seq (R := fun σ => σ.glob.vars "g" = 0)
    (.gassign fun σ _ => ⟨0, rfl, by simp [SeqPost, State.updGVar, upd]⟩) ?_
  refine .seq (R := fun σ => σ.glob.vars "g" = 0 + 1) (weaken (hcall 0) ?_) ?_
  · rintro (σ | ⟨_, σ⟩) h
    · exact h
    · exact h.elim
  refine .seq (R := fun σ => σ.glob.vars "g" = 0 + 1 + 1) (weaken (hcall _) ?_) ?_
  · rintro (σ | ⟨_, σ⟩) h
    · exact h
    · exact h.elim
  exact .retv fun σ hσ => ⟨2, by simp [evalExpr, hσ],
    by simp [counterSpec, Exit.retVal, Exit.state, State.gv, hσ]⟩

end LHL.Hoare.MixedExamples
