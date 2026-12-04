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
  The vcgen arm (`arms/vcgen.json`, `docs/arms/vcgen.md`): checks by
  module (`LHL/Tests/ArmScope.lean`).

  1. The closure of `LHL.Vcgen.VcgenHelpers` (the arm's scope) and of the
     programs: `Core`, `Notation`, `Interp.Sound`, `Lib.Data`, `Lib.Eval`,
     `Logic.Tables`, `Vcgen.Vcgen`, `Vcgen.VcgenHelpers` (and `Lean`, which the tactics
     import); in particular not `Vcgen.VcgenSoundAndComplete` (checked
     by name below), no exact contracts, no example, no other method.
  2. The forbidden-constant list of `arms/vcgen.json` is the current
     core's `BigStep` family, `Safe` and `ExactContracts`.
  3. No theorem in scope takes a semantic assumption.
  4. The example proofs (`LHL/Examples/Vcgen.lean`, `VcgenLoop.lean`) stay in the arm and
     their own proof terms mention no forbidden constant.
  5. Negative tests: a proof through the semantics, and one through the
     metatheory, are flagged.
-/
import LHL.Tests.ArmScope
import LHL.Examples.Vcgen
import LHL.Examples.VcgenLoop
import LHL.Vcgen.VcgenSoundAndComplete

open LHL.Tests.ArmScope

/--
info: closure of LHL.Vcgen.VcgenHelpers: [LHL.Core,
 LHL.Notation,
 LHL.Interp.Sound,
 LHL.Lib.Data,
 LHL.Lib.Eval,
 LHL.Logic.Tables,
 LHL.Vcgen.Vcgen,
 LHL.Vcgen.VcgenHelpers]; other modules all in Init or Lean: true
---
info: closure of LHL.Examples.Programs: [LHL.Core,
 LHL.Notation,
 LHL.Examples.Programs]; other modules all in Init or Lean: true
-/
#guard_msgs in
#arm_closure "vcgen"

open Lean Elab Command in
/-- The metatheory is not in the closure of the helpers (nor of the
    method's definitions). -/
elab "#vcgen_metatheory_outside" : command => do
  let env ← getEnv
  for root in [`LHL.Vcgen.VcgenHelpers, `LHL.Vcgen.Vcgen] do
    let c := closure env root
    logInfo m!"{root} reaches LHL.Vcgen.VcgenSoundAndComplete: \
      {c.contains `LHL.Vcgen.VcgenSoundAndComplete}; LHL.Logic.Contracts: \
      {c.contains `LHL.Logic.Contracts}"

/--
info: LHL.Vcgen.VcgenHelpers reaches LHL.Vcgen.VcgenSoundAndComplete: false; LHL.Logic.Contracts: false
---
info: LHL.Vcgen.Vcgen reaches LHL.Vcgen.VcgenSoundAndComplete: false; LHL.Logic.Contracts: false
-/
#guard_msgs in
#vcgen_metatheory_outside

/--
info: arms/vcgen.json: 92 forbidden constants, as the core defines them: true
-/
#guard_msgs in
#arm_forbidden_list "vcgen"

/--
info: 286 theorems in the scope (outside Core and Interp.Sound); with a semantic assumption: []
-/
#guard_msgs in
#arm_hypotheses "vcgen"

/--
info: 15 references checked
-/
#guard_msgs in
#arm_check_refs "vcgen" LHL.Examples.Vcgen [LHL.Vcgen.Examples.fact_vc,
  LHL.Vcgen.Examples.factMain_vc, LHL.Vcgen.Examples.factProg_provable,
  LHL.Vcgen.Examples.arrayMax_vc, LHL.Vcgen.Examples.arrayMax_vc',
  LHL.Vcgen.Examples.arrayMax_provable, LHL.Vcgen.Examples.bytes_procs_vc,
  LHL.Vcgen.Examples.bytes_main_vc, LHL.Vcgen.Examples.bytesProg_provable,
  LHL.Vcgen.Examples.clamp_program_vc, LHL.Vcgen.Examples.clampProg_provable,
  LHL.Vcgen.Examples.bvProg_vc, LHL.Vcgen.Examples.bvProg_provable,
  LHL.Vcgen.Examples.chain10_vc,
  LHL.Vcgen.Examples.chain10_provable]

/--
info: 2 references checked
-/
#guard_msgs in
#arm_check_refs "vcgen" LHL.Examples.VcgenLoop [LHL.Vcgen.Examples.Loop.clip_vc,
  LHL.Vcgen.Examples.Loop.clip_provable]

namespace LHL.Tests.VcgenScope

open LHL LHL.Vcgen

/-- Through the semantics: inverts `BigStep` (forbidden in this arm). -/
theorem uses_semantics : Holds ⟨fun _ => True, fun _ _ => True⟩
    { ints := [], arrays := [], procs := [(⟨"main"⟩, ⟨[], [], .skip⟩)], main := ⟨"main"⟩ } :=
  ⟨_, rfl, fun _ _ _ o ho => by cases ho; exact ⟨_, rfl, trivial⟩⟩

/-- Through the metatheory (outside the scope): a `Safe` statement under
    the exact contracts. -/
theorem uses_metatheory : Safe (fun _ => none) .skip ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩
    (fun _ => True) :=
  vc_sound_discharged (exact_discharged _) (ac := .skip) (U := []) (V := []) rfl
    (σ₀ := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩) trivial

end LHL.Tests.VcgenScope

/--
info: LHL.Tests.VcgenScope.uses_semantics: layer violations []; mentions forbidden constants: true (LHL.BigStep: true, LHL.Safe: true)
-/
#guard_msgs in
#arm_check_local "vcgen" LHL.Tests.VcgenScope.uses_semantics

/--
info: LHL.Tests.VcgenScope.uses_metatheory: layer violations [LHL.ExactContracts,
 LHL.Vcgen.exact_discharged,
 LHL.Vcgen.vc_sound_discharged]; mentions forbidden constants: true (LHL.BigStep: false, LHL.Safe: true)
-/
#guard_msgs in
#arm_check_local "vcgen" LHL.Tests.VcgenScope.uses_metatheory
