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
  The hoare arm (`arms/hoare.json`, `docs/arms/hoare.md`): checks by
  module (`LHL/Tests/ArmScope.lean`).

  1. The closure of the scope `LHL.Hoare.HoareHelpers` and of the
     programs: exactly `Core`, `Notation`, `Interp.Sound`, `Lib.Data`,
     `Lib.Eval`, `Logic.Tables`, `Hoare.Hoare`, `Hoare.HoareHelpers`; in particular the metatheory
     `LHL.Hoare.HoareSoundAndComplete` is not in it (checked by name as
     well), nor `Logic.Contracts` (exact contracts), any example, or
     another method.
  2. The forbidden-constant list of `arms/hoare.json` is the current
     core's `BigStep` family, `Safe` and `ExactContracts`.
  3. No theorem in scope takes a hypothesis about `Safe`, `BigStep` or
     `ExactContracts`.
  4. The reference proofs (`LHL/Examples/Hoare.lean`,
     `LHL/Examples/HoareLoop.lean`) stay in the arm and
     their own proof terms mention no forbidden constant.
  5. Negative tests: a proof through the semantics, one through the
     metatheory (`programProvable_iff_holds`), and one through the
     semantic discharge of contracts, are flagged.
-/
import LHL.Tests.ArmScope
import LHL.Examples.Hoare
import LHL.Examples.HoareLoop
import LHL.Hoare.HoareSoundAndComplete

open LHL.Tests.ArmScope

/--
info: closure of LHL.Hoare.HoareHelpers: [LHL.Core,
 LHL.Notation,
 LHL.Hoare.Hoare,
 LHL.Hoare.HoareHelpers,
 LHL.Interp.Sound,
 LHL.Lib.Data,
 LHL.Lib.Eval,
 LHL.Logic.Tables]; other modules all in Init or Lean: true
---
info: closure of LHL.Examples.Programs: [LHL.Core,
 LHL.Notation,
 LHL.Examples.Programs]; other modules all in Init or Lean: true
-/
#guard_msgs in
#arm_closure "hoare"

open Lean Elab Command in
/-- The metatheory is outside the closure of the helpers. -/
elab "#hoare_metatheory_outside" : command => do
  let c := closure (← getEnv) `LHL.Hoare.HoareHelpers
  logInfo m!"LHL.Hoare.HoareSoundAndComplete in the closure of LHL.Hoare.HoareHelpers: \
    {c.contains `LHL.Hoare.HoareSoundAndComplete}"

/--
info: LHL.Hoare.HoareSoundAndComplete in the closure of LHL.Hoare.HoareHelpers: false
-/
#guard_msgs in
#hoare_metatheory_outside

/--
info: arms/hoare.json: 92 forbidden constants, as the core defines them: true
-/
#guard_msgs in
#arm_forbidden_list "hoare"

/--
info: 318 theorems in the scope (outside Core and Interp.Sound); with a semantic assumption: []
-/
#guard_msgs in
#arm_hypotheses "hoare"

/--
info: 17 references checked
-/
#guard_msgs in
#arm_check_refs "hoare" LHL.Examples.Hoare [LHL.Hoare.Examples.fact_valid,
  LHL.Hoare.Examples.factMain_provable, LHL.Hoare.Examples.arrayMax_provable,
  LHL.Hoare.Examples.write32_valid, LHL.Hoare.Examples.bytesProg_provable,
  LHL.Hoare.Examples.clampProg_provable, LHL.Hoare.Examples.rangeProg_provable,
  LHL.Hoare.Examples.addAll_provable, LHL.Hoare.Examples.max3_provable,
  LHL.Hoare.Examples.countdown_derivable, LHL.Hoare.Examples.once_derivable,
  LHL.Hoare.Examples.bvProg_provable, LHL.Hoare.Examples.twice_provable,
  LHL.Hoare.Examples.svBug_not_holds, LHL.Hoare.Examples.arrayMaxBuggy_not_holds,
  LHL.Hoare.Examples.divProg_not_holds, LHL.Hoare.Examples.noValProg_not_holds]

/--
info: 1 references checked
-/
#guard_msgs in
#arm_check_refs "hoare" LHL.Examples.HoareLoop [LHL.Hoare.Examples.Loop.program_ok]

namespace LHL.Tests.HoareScope

open LHL

/-- The one-procedure program `main: skip`. -/
def skipProg : Program :=
  { ints := [], arrays := [], procs := [(⟨"main"⟩, ⟨[], [], .skip⟩)], main := ⟨"main"⟩ }

def trivialSpec : Spec := ⟨fun _ => True, fun _ _ => True⟩

/-- Through the semantics: inverts `BigStep` (forbidden in this arm). -/
theorem uses_semantics : Hoare.ProgramProvable trivialSpec skipProg :=
  (Hoare.programProvable_iff_holds _ _).2
    ⟨_, rfl, fun _ _ _ o ho => by cases ho; exact ⟨_, rfl, trivial⟩⟩

/-- Through the metatheory only: `Holds` proved by a derivation, then
    turned into `ProgramProvable` by completeness. -/
theorem uses_metatheory : Hoare.ProgramProvable trivialSpec skipProg :=
  (Hoare.programProvable_iff_holds _ _).2
    (Hoare.holds_of_programProvable
      (Hoare.programProvable_of_main ⟨_, rfl, fun _ _ _ => .skip fun _ _ => trivial⟩))

/-- Through the semantic discharge of contracts (`Discharged`). -/
theorem uses_mixed : Holds trivialSpec skipProg :=
  Hoare.holds_of_hoare_discharged (Γ := specContracts _ [])
    (Hoare.Valid.discharged (Hoare.specContracts_valid (fun _ _ h => nomatch h)))
    ⟨_, rfl, fun _ _ _ => .skip fun _ _ => trivial⟩

/-- In the arm: the helpers alone. -/
theorem in_arm : Hoare.ProgramProvable trivialSpec skipProg :=
  Hoare.programProvable_of_main ⟨_, rfl, fun _ _ _ => .skip fun _ _ => trivial⟩

end LHL.Tests.HoareScope

/--
info: LHL.Tests.HoareScope.uses_semantics: layer violations [LHL.Hoare.programProvable_iff_holds]; mentions forbidden constants: true (LHL.BigStep: true, LHL.Safe: true)
-/
#guard_msgs in
#arm_check_local "hoare" LHL.Tests.HoareScope.uses_semantics
/--
info: LHL.Tests.HoareScope.uses_metatheory: layer violations [LHL.Hoare.holds_of_programProvable,
 LHL.Hoare.programProvable_iff_holds]; mentions forbidden constants: false (LHL.BigStep: false, LHL.Safe: false)
-/
#guard_msgs in
#arm_check_local "hoare" LHL.Tests.HoareScope.uses_metatheory
/--
info: LHL.Tests.HoareScope.uses_mixed: layer violations [LHL.Hoare.holds_of_hoare_discharged,
 LHL.Hoare.Valid.discharged]; mentions forbidden constants: false (LHL.BigStep: false, LHL.Safe: false)
-/
#guard_msgs in
#arm_check_local "hoare" LHL.Tests.HoareScope.uses_mixed
/--
info: LHL.Tests.HoareScope.in_arm: layer violations []; mentions forbidden constants: false (LHL.BigStep: false, LHL.Safe: false)
-/
#guard_msgs in
#arm_check_local "hoare" LHL.Tests.HoareScope.in_arm
