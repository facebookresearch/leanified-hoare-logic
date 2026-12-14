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

/- Axiom audit of the weakest-precondition method: run with
   `lake env lean LHL/Tests/WPAxioms.lean`.  Every line must print
   `[propext, Classical.choice, Quot.sound]` or a subset. -/
import LHL.WP.WPSoundAndComplete
import LHL.Examples.WPMixed

open LHL LHL.WP

#print axioms programProvable_iff_holds
#print axioms sound
#print axioms complete
#print axioms exact_valid
#print axioms safe_iff
#print axioms holds_iff_programWp
#print axioms procHolds_iff_procWp
#print axioms procHolds_of_valid
#print axioms sound_discharged
#print axioms procHolds_of_specs
#print axioms holds_of_specs
#print axioms procHolds_of_specs_discharged
#print axioms holds_of_specs_discharged
#print axioms WpD.call_exact
#print axioms WpD.conj
#print axioms WpD.frame_local
#print axioms WpD.ite_cases
#print axioms programProvable_of_specs
#print axioms WpD.seq_iff
#print axioms WpD.ite_iff
#print axioms WpD.store_iff
#print axioms WpD.lcall_iff
#print axioms WpD.while_seq
#print axioms WpD.whileInv_framed
#print axioms WpD.while_seq_framed
#print axioms WpD.while_unfold_iff
#print axioms WpD.lcall_framed
#print axioms WpD.lcall_returning_framed
#print axioms WpD.call_void_framed
#print axioms ite_error_right_eq_ok
#print axioms LHL.Lib.evalExpr_aread
#print axioms LHL.Lib.evalBExpr_and_eq_false
#print axioms evalBExpr_or_true
#print axioms LHL.WP.Examples.factMain_provable
#print axioms LHL.WP.Examples.arrayMax_provable
#print axioms LHL.WP.Examples.write32_procWp
#print axioms LHL.WP.Examples.counter_provable
#print axioms LHL.WP.Examples.bytesMain_provable
#print axioms LHL.WP.MixedExamples.factMain_holds
#print axioms LHL.WP.MixedExamples.bytesMain_holds_mixed
