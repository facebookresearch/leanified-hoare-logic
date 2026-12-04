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
  The wp arm (`arms/wp.json`, `docs/arms/wp.md`): checks by module
  (`LHL/Tests/ArmScope.lean`).

  1. The closure of `LHL.WP.WPHelpers` (the arm's scope) is `Core`,
     `Notation`, `Interp.Sound`, `Lib.Data`, `Lib.Eval`, `Logic.Tables`,
     `WP.WP`, `WP.WPHelpers`
     (and `Init`/`Lean`); in particular `LHL.WP.WPSoundAndComplete`
     (soundness, completeness, mixed tables) is not in it.  The programs'
     closure is `Core` and `Notation`.
  2. The forbidden-constant list of `arms/wp.json` is the current core's
     `BigStep` family, `Safe` and `ExactContracts`.
  3. No theorem in scope takes a semantic assumption.
  4. The reference proofs (`LHL/Examples/WP.lean`) stay in the arm and
     their own proof terms mention no forbidden constant.
  5. Negative tests: a proof through the semantics, and one through
     `LHL.WP.WPSoundAndComplete`, are flagged.
-/
import LHL.Tests.ArmScope
import LHL.Examples.WP
import LHL.WP.WPSoundAndComplete

open LHL.Tests.ArmScope

/--
info: closure of LHL.WP.WPHelpers: [LHL.Core,
 LHL.Notation,
 LHL.Interp.Sound,
 LHL.Lib.Data,
 LHL.Lib.Eval,
 LHL.Logic.Tables,
 LHL.WP.WP,
 LHL.WP.WPHelpers]; other modules all in Init or Lean: true
---
info: closure of LHL.Examples.Programs: [LHL.Core,
 LHL.Notation,
 LHL.Examples.Programs]; other modules all in Init or Lean: true
-/
#guard_msgs in
#arm_closure "wp"

open Lean Elab Command in
/-- Whether a module is in the import closure of the arm's scope. -/
elab "#wp_scope_reaches " m:ident : command => do
  let a ← readArm "wp"
  let c := closure (← getEnv) a.scope
  logInfo m!"{m.getId} in the closure of {a.scope}: {c.contains m.getId}"

/--
info: LHL.WP.WPSoundAndComplete in the closure of LHL.WP.WPHelpers: false
-/
#guard_msgs in
#wp_scope_reaches LHL.WP.WPSoundAndComplete

/--
info: LHL.Logic.Contracts in the closure of LHL.WP.WPHelpers: false
-/
#guard_msgs in
#wp_scope_reaches LHL.Logic.Contracts

/--
info: arms/wp.json: 92 forbidden constants, as the core defines them: true
-/
#guard_msgs in
#arm_forbidden_list "wp"

/--
info: 334 theorems in the scope (outside Core and Interp.Sound); with a semantic assumption: []
-/
#guard_msgs in
#arm_hypotheses "wp"

/--
info: 10 references checked
-/
#guard_msgs in
#arm_check_refs "wp" LHL.Examples.WP [LHL.WP.Examples.fact_procWp,
  LHL.WP.Examples.factMain_provable, LHL.WP.Examples.arrayMax_provable,
  LHL.WP.Examples.write32_procWp, LHL.WP.Examples.counter_provable,
  LHL.WP.Examples.bytesMain_provable,
  LHL.WP.Examples.svBug_not_holds, LHL.WP.Examples.arrayMaxBuggy_not_holds,
  LHL.WP.Examples.divProg_not_holds, LHL.WP.Examples.noValProg_not_holds]

namespace LHL.Tests.WPScope

open LHL

/-- Through the semantics: inverts `BigStep` (forbidden in this arm). -/
theorem uses_semantics : Holds ⟨fun _ => True, fun _ _ => True⟩
    { ints := [], arrays := [], procs := [(⟨"main"⟩, ⟨[], [], .skip⟩)], main := ⟨"main"⟩ } :=
  ⟨_, rfl, fun _ _ _ o ho => by cases ho; exact ⟨_, rfl, trivial⟩⟩

/-- Through `LHL.WP.WPSoundAndComplete` (outside the scope). -/
theorem uses_metatheory : WP.ProgramProvable ⟨fun _ => True, fun _ _ => True⟩
    { ints := [], arrays := [], procs := [(⟨"main"⟩, ⟨[], [], .skip⟩)], main := ⟨"main"⟩ } :=
  (WP.programProvable_iff_holds _ _).2 uses_semantics

/-- Through the mixed tables of `LHL.WP.WPSoundAndComplete`. -/
theorem uses_mixed : Holds ⟨fun _ => True, fun _ _ => True⟩
    { ints := [], arrays := [], procs := [(⟨"main"⟩, ⟨[], [], .skip⟩)], main := ⟨"main"⟩ } :=
  WP.holds_of_programWp_discharged (Γ := specContracts _ [])
    (WP.Valid.discharged (WP.specContracts_valid (fun _ _ h => nomatch h)))
    ⟨_, rfl, fun _ _ _ => .skip trivial⟩

end LHL.Tests.WPScope

/--
info: LHL.Tests.WPScope.uses_semantics: layer violations []; mentions forbidden constants: true (LHL.BigStep: true, LHL.Safe: true)
-/
#guard_msgs in
#arm_check_local "wp" LHL.Tests.WPScope.uses_semantics

/--
info: LHL.Tests.WPScope.uses_metatheory: layer violations [LHL.WP.programProvable_iff_holds]; mentions forbidden constants: true (LHL.BigStep: true, LHL.Safe: true)
-/
#guard_msgs in
#arm_check_local "wp" LHL.Tests.WPScope.uses_metatheory

/--
info: LHL.Tests.WPScope.uses_mixed: layer violations [LHL.WP.holds_of_programWp_discharged,
 LHL.WP.Valid.discharged]; mentions forbidden constants: false (LHL.BigStep: false, LHL.Safe: false)
-/
#guard_msgs in
#arm_check_local "wp" LHL.Tests.WPScope.uses_mixed
