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
  wp examples outside the arm (untrusted): they use
  `LHL/WP/WPSoundAndComplete.lean`.

  * `factMain_holds`, `arrayMax_holds`, `counter_holds`,
    `bytesMain_holds`: the reference proofs of `LHL/Examples/WP.lean`
    turned into `Holds` by `programProvable_iff_holds`.
  * `bytesMain_holds_mixed`: `main` of `bytesProg` derived under the
    table of `write32` and `read32`, with `write32`'s contract discharged
    by the semantic proof `LHL.Examples.write32_holds` and `read32`'s by
    a derivation of its body (a `ProcHolds` proved some other way stands
    in for a derivation).
-/

import LHL.WP.WPSoundAndComplete
import LHL.Examples.WP
import LHL.Examples.Proofs

namespace LHL.WP.MixedExamples

open LHL LHL.Examples LHL.WP.Examples

theorem factMain_holds : Holds factMainSpec factProg :=
  (programProvable_iff_holds _ _).1 factMain_provable

theorem arrayMax_holds : Holds arrayMaxSpec arrayMax :=
  (programProvable_iff_holds _ _).1 arrayMax_provable

theorem counter_holds : Holds counterSpec counterProg :=
  (programProvable_iff_holds _ _).1 counter_provable

theorem bytesMain_holds : Holds bytesSpec bytesProg :=
  (programProvable_iff_holds _ _).1 bytesMain_provable

/-- `write32` is discharged by the semantic proof of
    `LHL/Examples/Proofs.lean`; `read32` by a derivation of its body. -/
theorem bytes_discharged :
    ∀ p s, specOf bytesSpecs p = some s → SpecDischarged bytesProg.table bytesSpecs p s := by
  intro p s hs
  simp only [bytesSpecs, specOf] at hs
  split at hs
  · next hp => cases hs; subst hp; exact .inl LHL.Examples.write32_holds
  split at hs
  · next hp => cases hs; subst hp; exact .inr (read32_procWp _)
  · cases hs

theorem bytesMain_holds_mixed : Holds bytesSpec bytesProg :=
  holds_of_specs_discharged bytes_discharged bytesMain_programWp

end LHL.WP.MixedExamples
