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
  Axiom audit of the Hoare method: its metatheory, its helpers and its
  examples.  Run with `lake env lean LHL/Tests/HoareAxioms.lean`; every
  line must list a subset of `propext`, `Classical.choice`, `Quot.sound`.
-/
import LHL.Hoare.HoareSoundAndComplete
import LHL.Examples.Hoare
import LHL.Examples.HoareLoop
import LHL.Examples.HoareMixed

open LHL.Hoare

-- the task statement and the metatheory
#print axioms programProvable_iff_holds
#print axioms holds_of_programProvable
#print axioms sound
#print axioms complete
#print axioms exact_valid
#print axioms safe_iff_derivable
#print axioms holds_iff_derivable
#print axioms sound_discharged
#print axioms contracts_safe_discharged
#print axioms holds_of_hoare_discharged
#print axioms call_exact
#print axioms lcall_exact
#print axioms procHolds_of_specs
#print axioms holds_of_specs
#print axioms specContracts_valid_lib
#print axioms procHolds_of_specs_lib
#print axioms holds_of_specs_lib
-- helpers (proved from the rules)
#print axioms consequence
#print axioms conj
#print axioms forall_pre
#print axioms exists_elim
#print axioms disj
#print axioms pointwise
#print axioms ite_of_true
#print axioms ite_of_false
#print axioms frame
#print axioms frame_var
#print axioms evalExpr_of_total
#print axioms evalBExpr_of_total
#print axioms assign_total
#print axioms store_cont
#print axioms while_bw
#print axioms ite_bw
#print axioms specContracts_valid
#print axioms programProvable_of_specs
#print axioms programProvable_of_main
#print axioms exists_ok_imp_true
#print axioms exists_ok_imp_false
#print axioms exists_ok_imp_both
#print axioms LHL.Hoare.seq_assoc
#print axioms LHL.Hoare.seq_assoc'
#print axioms while_unfold
#print axioms while_framed
#print axioms while_seq_bw
#print axioms while_framed_bw
#print axioms call_returning_bw
#print axioms lcall_returning_bw
#print axioms call_void_bw
#print axioms call_framed
#print axioms lcall_framed
#print axioms lcall_returning_framed
#print axioms call_returning_framed
#print axioms call_void_framed
#print axioms lcall_returning_framed_bw
#print axioms call_returning_framed_bw
#print axioms call_void_framed_bw
-- examples
#print axioms LHL.Hoare.Examples.fact_valid
#print axioms LHL.Hoare.Examples.factMain_provable
#print axioms LHL.Hoare.Examples.arrayMax_provable
#print axioms LHL.Hoare.Examples.write32_valid
#print axioms LHL.Hoare.Examples.bytesProg_provable
#print axioms LHL.Hoare.Examples.clampProg_provable
#print axioms LHL.Hoare.Examples.rangeProg_provable
#print axioms LHL.Hoare.Examples.addAll_provable
#print axioms LHL.Hoare.Examples.max3_provable
#print axioms LHL.Hoare.Examples.countdown_derivable
#print axioms LHL.Hoare.Examples.once_derivable
#print axioms LHL.Hoare.Examples.bvProg_provable
#print axioms LHL.Hoare.Examples.twice_provable
#print axioms LHL.Hoare.Examples.Loop.program_ok
#print axioms LHL.Hoare.MixedExamples.factMain_holds
#print axioms LHL.Hoare.MixedExamples.write32_holds
#print axioms LHL.Hoare.MixedExamples.clampProg_holds_lib
#print axioms LHL.Hoare.MixedExamples.counterProg_holds
