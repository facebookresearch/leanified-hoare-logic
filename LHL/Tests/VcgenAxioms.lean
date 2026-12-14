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

-- Axiom audit of the vcgen method: the metatheory's main theorems and
-- the example proofs (run with `lake env lean LHL/Tests/VcgenAxioms.lean`).
import LHL.Examples.VcgenHolds
import LHL.Examples.VcgenLoop

open LHL.Vcgen

#print axioms programProvable_iff_holds
#print axioms holds_of_programProvable
#print axioms vc_sound
#print axioms holds_of_vc
#print axioms holds_of_mainVC
#print axioms procHolds_of_vc
#print axioms vc_complete
#print axioms exactAnns_procsVC
#print axioms procsVC_valid
#print axioms vc_sound_discharged
#print axioms triple_iff
#print axioms procHolds_iff
#print axioms holds_iff
#print axioms holds_iff_main
#print axioms vcj_sound
#print axioms vcj_complete
#print axioms vc_decomp
#print axioms rel_frame
#print axioms vcj_mono
#print axioms MainVC.of_procVC
#print axioms ProgramProvable.of_programVC
#print axioms LHL.Vcgen.Examples.factProg_provable
#print axioms LHL.Vcgen.Examples.arrayMax_provable
#print axioms LHL.Vcgen.Examples.arrayMax_vc'
#print axioms LHL.Vcgen.Examples.bytesProg_provable
#print axioms LHL.Vcgen.Examples.clamp_program_vc
#print axioms LHL.Vcgen.Examples.clampProg_provable
#print axioms LHL.Vcgen.Examples.bvProg_provable
#print axioms LHL.Vcgen.Examples.chain10_provable
#print axioms LHL.Vcgen.Examples.Loop.clip_provable
#print axioms LHL.Vcgen.Examples.factProg_holds
#print axioms LHL.Vcgen.Examples.fact_holds
