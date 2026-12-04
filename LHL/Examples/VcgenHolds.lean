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
  The vcgen examples (`LHL/Examples/Vcgen.lean`) as `Holds` and
  `ProcHolds` statements, through the metatheory
  (`LHL/Vcgen/VcgenSoundAndComplete.lean`): outside the arm.
-/

import LHL.Examples.Vcgen
import LHL.Vcgen.VcgenSoundAndComplete

namespace LHL.Vcgen.Examples

open LHL LHL.Vcgen LHL.Examples

theorem fact_holds : ProcHolds factSpec factProg.table "fact" :=
  procHolds_of_vc fact_vc ⟨factProc, rfl, fun _ hlen hpre =>
    ⟨⟨fun _ hp => by obtain rfl : factProc = _ := Option.some.inj hp; exact hlen, hpre⟩,
      fun _ h => h⟩⟩

theorem factProg_holds : Holds factMainSpec factProg := holds_of_programProvable factProg_provable

theorem arrayMax_holds : Holds arrayMaxSpec arrayMax := holds_of_programProvable arrayMax_provable

theorem write32_holds : ProcHolds write32Spec bytesProg.table "write32" :=
  procHolds_of_vc bytes_procs_vc ⟨write32, rfl, fun _ hlen hpre =>
    ⟨⟨fun _ hp => by obtain rfl : write32 = _ := Option.some.inj hp; exact hlen, hpre⟩,
      fun _ h => h⟩⟩

theorem bytesProg_holds : Holds bytesSpec bytesProg := holds_of_programProvable bytesProg_provable

theorem clampProg_holds : Holds clampMainSpec clampProg := holds_of_vc clamp_program_vc

theorem chain10_holds : Holds safetySpec (chain 10) := holds_of_programProvable chain10_provable

end LHL.Vcgen.Examples
