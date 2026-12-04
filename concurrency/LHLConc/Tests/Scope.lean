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
  The two concurrent arms, checked by modules (as `LHL/Tests/OpsemScope.lean`
  checks the sequential opsem arm).

  1. `#conc_closure`: the import closure of each arm's scope module.
     `LHLConc.Scope.Opsem` (arm `conc-opsem`): the sequential opsem
     scope (`LHL.Core`, `LHL.Notation`, `LHL.Interp.Sound`, `LHL.Lib.Data`,
     `LHL.Opsem.Scope`) and the trusted concurrent base with its notation
     (`LHLConc.Syntax`, `Semantics`, `Notation`); in particular no
     `LHLConc.Lemmas`, `Adequacy` or `RG`, no `LHL.Lib.Eval`.
     `LHLConc.Scope.RG` (arm `conc-rg`): the rely-guarantee library,
     `ProgramProvable`, the WP calculus with its helpers and soundness.
  2. `#conc_scope_theorems`: the theorems written in the source of the
     concurrent modules of the conc-opsem closure: none.
  3. `#conc_check_examples`: each arm's worked example
     (`LHLConc/Examples/Worked.lean`, `RGWorked.lean`) imports only its
     scope, and its theorems reach, through the example's own constants,
     only constants of the scope's closure; the rely-guarantee example's
     own constants mention none of the constants `arms/conc-rg.json`
     forbids (`conc_rg_forbidden`, the same list).
-/
import LHLConc.Examples.Worked
import LHLConc.Examples.RGWorked
import Lean

namespace LHLConc.Tests.Scope

open Lean Elab Command Meta

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

/-- The import closure of a module of the environment (itself included). -/
partial def closure (env : Environment) (root : Name) : Array Name := Id.run do
  let names := env.header.moduleNames
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  while h : todo.size > 0 do
    let m := todo.back
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := names.idxOf? m then
      for imp in env.header.moduleData[i]!.imports do todo := todo.push imp.module
  return seen.toArray.qsort Name.lt

def isOurs (m : Name) : Bool := (`LHL).isPrefixOf m || (`LHLConc).isPrefixOf m

elab "#conc_closure " id:ident : command => do
  let env ← getEnv
  let c := closure env id.getId
  logInfo m!"closure of {id.getId}: {(c.filter isOurs).toList}; \
    other modules all in Init or Lean: {(c.filter (!isOurs ·)).all fun m =>
      (`Init).isPrefixOf m || (`Lean).isPrefixOf m || (`Std).isPrefixOf m}"

/-- Theorems written in the source (with a declaration range) of module `m`. -/
def sourceTheorems (m : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if moduleOf env n == some m && (← findDeclarationRanges? n).isSome then
        out := out.push n
  return out.qsort Name.lt

elab "#conc_scope_theorems" : command => do
  let env ← getEnv
  for m in (closure env `LHLConc.Scope.Opsem).filter ((`LHLConc).isPrefixOf ·) do
    logInfo m!"{m}: {(← sourceTheorems m).toList}"

/-- The constants `arms/conc-rg.json` forbids (each with everything below it). -/
def conc_rg_forbidden : Array Name :=
  #[`LHL.Conc.CStep, `LHL.Conc.Reach, `LHL.Conc.CSafe, `LHL.Conc.RG.SafeN, `LHL.Conc.RG.StepSafe,
    `LHL.Conc.RG.ValidN, `LHL.BigStep, `LHL.Safe, `LHL.ExactContracts]

/-- From `root`, through the constants of module `own`: the constants of
    other modules outside `allowed`, and the forbidden constants the
    constants of `own` mention (by the forbidden name that matches). -/
partial def walk (env : Environment) (own : Name) (allowed : Array Name) (forbidden : Array Name)
    (root : Name) : Array Name × Array Name := Id.run do
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut outside := #[]
  let mut uses := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    match moduleOf env n with
    | some m =>
      if m == own then
        for c in ci.getUsedConstantsAsSet do
          for f in forbidden do
            if f.isPrefixOf c then uses := uses.push f
          todo := todo.push c
      else if isOurs m && !allowed.contains m then outside := outside.push n
    | none => pure ()
  return (outside.qsort Name.lt, (uses.qsort Name.lt).toList.eraseDups.toArray)

elab "#conc_check_example " ex:ident scope:ident thm:ident forbid:ident : command => do
  let env ← getEnv
  let allowed := closure env scope.getId
  let imports := (closure env ex.getId).filter fun m => isOurs m && m != ex.getId
  let bad := imports.filter (!allowed.contains ·)
  let forbidden := if forbid.getId == `none then #[] else conc_rg_forbidden
  let (outside, uses) := walk env ex.getId allowed forbidden thm.getId
  logInfo m!"{thm.getId}: imports outside the scope {bad.toList}; constants outside \
    {outside.toList}; forbidden constants used {uses.toList}"

end LHLConc.Tests.Scope

open LHLConc.Tests.Scope

/--
info: closure of LHLConc.Scope.Opsem: [LHL.Core,
 LHL.Notation,
 LHLConc.Notation,
 LHLConc.Semantics,
 LHLConc.Syntax,
 LHL.Interp.Sound,
 LHL.Lib.Data,
 LHL.Opsem.Scope,
 LHLConc.Scope.Opsem]; other modules all in Init or Lean: true
-/
#guard_msgs in
#conc_closure LHLConc.Scope.Opsem

/--
info: closure of LHLConc.Scope.RG: [LHL.Core,
 LHL.Notation,
 LHLConc.Lemmas,
 LHLConc.Notation,
 LHLConc.RG,
 LHLConc.Semantics,
 LHLConc.Syntax,
 LHL.Interp.Sound,
 LHL.Lib.Data,
 LHL.Lib.Eval,
 LHL.Logic.Contracts,
 LHL.Logic.Tables,
 LHL.WP.WP,
 LHL.WP.WPHelpers,
 LHL.WP.WPSoundAndComplete,
 LHLConc.RG.Arrays,
 LHLConc.RG.Assn,
 LHLConc.RG.Call,
 LHLConc.RG.Par,
 LHLConc.RG.Program,
 LHLConc.RG.Rules,
 LHLConc.RG.Tactic,
 LHLConc.RG.Triple,
 LHLConc.Scope.RG]; other modules all in Init or Lean: true
-/
#guard_msgs in
#conc_closure LHLConc.Scope.RG

/--
info: LHLConc.Notation: []
---
info: LHLConc.Semantics: []
---
info: LHLConc.Syntax: []
---
info: LHLConc.Scope.Opsem: []
-/
#guard_msgs in
#conc_scope_theorems

/--
info: LHL.Conc.Examples.Worked.program_holds: imports outside the scope []; constants outside []; forbidden constants used []
-/
#guard_msgs in
#conc_check_example LHLConc.Examples.Worked LHLConc.Scope.Opsem LHL.Conc.Examples.Worked.program_holds none

/--
info: LHL.Conc.Examples.RGWorked.program_provable: imports outside the scope []; constants outside []; forbidden constants used []
-/
#guard_msgs in
#conc_check_example LHLConc.Examples.RGWorked LHLConc.Scope.RG LHL.Conc.Examples.RGWorked.program_provable rg

/-! Negative test: the opsem example, read with the rely-guarantee arm's
forbidden constants, is flagged. -/
/--
info: LHL.Conc.Examples.Worked.program_holds: imports outside the scope []; constants outside []; forbidden constants used [LHL.BigStep,
 LHL.Conc.CSafe,
 LHL.Conc.CStep,
 LHL.Conc.Reach]
-/
#guard_msgs in
#conc_check_example LHLConc.Examples.Worked LHLConc.Scope.Opsem LHL.Conc.Examples.Worked.program_holds rg
