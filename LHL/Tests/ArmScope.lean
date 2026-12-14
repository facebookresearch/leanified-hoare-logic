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
  Shared checks for the arm scope tests (`LHL/Tests/HoareScope.lean`,
  `LHL/Tests/WpScope.lean`).  An arm is described by `arms/<arm>.json`:
  its scope module and the constants its proofs may not mention.

  * `#arm_closure "arm"`: the `LHL` modules of the import closure of the
    scope and of the example programs; an error if a module outside the
    arm is in it (completeness, `Mixed`, `Logic.Contracts`, the
    interpreter's completeness and fast half, examples, another arm).
  * `#arm_forbidden_list "arm"`: the JSON list is exactly `LHL.BigStep`
    with every constant of its namespace (constructors, recursors),
    `LHL.Safe`, `LHL.ExactContracts` and their equation lemmas, as the
    current core defines them.
  * `#arm_hypotheses "arm"`: no theorem of the scope (outside `LHL.Core`
    and the refutation lemmas of `LHL.Interp.Sound`) takes a semantic
    assumption: a hypothesis mentioning `Safe` or `ExactContracts`, or
    quantifying over `BigStep` runs (`∀ o, BigStep … o → …`, `Safe`
    unfolded).  A hypothesis that is itself a run (`BigStep F c σ o`, as
    in the soundness induction) only consumes executions and is allowed.
    So nothing in scope lets a `Safe` proof stand in for a derivation.
  * `#arm_check_refs "arm" Module [refs]`: each reference stays in the
    allowed modules (closure of the scope and of the programs; layer rule
    as in `OpsemScope.lean`), and the proof terms of its own module
    mention no forbidden constant (the rule `lhl-check` applies to a
    submission's own constants).
  * `#arm_check_local "arm" name`: both checks on a theorem of the test
    file (negative tests).
-/
import Lean

namespace LHL.Tests.ArmScope

open Lean Elab Command Meta

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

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

def isLHL (m : Name) : Bool := (`LHL).isPrefixOf m

/-- Equation lemmas belong to the module of their definition. -/
def homeOf (env : Environment) (n : Name) : Option Name :=
  match n with
  | .str p s =>
    if (s.startsWith "eq_" || s == "eq_def") && env.contains p then moduleOf env p
    else moduleOf env n
  | _ => moduleOf env n

/-- The arm's description, read from `arms/<arm>.json` next to the
    library root. -/
structure Arm where
  scope : Name
  forbidden : Array Name

def readArm (arm : String) : CommandElabM Arm := do
  let file : System.FilePath := (← getFileName)
  -- `<root>/LHL/Tests/X.lean` → `<root>/arms/<arm>.json`
  let root := (file.parent.bind (·.parent)).bind (·.parent) |>.getD "."
  let path := root / "arms" / s!"{arm}.json"
  let txt ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse txt)
  let scope ← IO.ofExcept (j.getObjValAs? String "scope")
  let fs ← IO.ofExcept (j.getObjValAs? (Array String) "proof_forbidden_constants")
  return { scope := scope.toName, forbidden := fs.map String.toName }

def allowedModules (env : Environment) (a : Arm) : Array Name :=
  ((closure env a.scope) ++ closure env `LHL.Examples.Programs).qsort Name.lt
    |>.toList.eraseDups.toArray

/-- Modules no arm other than opsem may reach, by name pattern. -/
def outsideArm (arm : String) (m : Name) : Bool :=
  let s := m.toString
  -- the arm's own directories, before and after the methods restructuring
  -- (`LHL.Wp` → `LHL.WP`, `LHL.Vc` → `LHL.Vcgen`)
  let mine := match arm with
    | "hoare" => ["Hoare"] | "wp" => ["Wp", "WP"] | "vcgen" => ["Vc", "Vcgen"] | _ => ["Opsem"]
  let other := ["Hoare", "Wp", "WP", "Vc", "Vcgen", "Opsem"].filter (!mine.contains ·)
  s.endsWith ".Complete" || s.endsWith ".Mixed" || s.endsWith "Examples" ||
  s.endsWith "SoundAndComplete" ||
  s == "LHL.Logic.Contracts" || s == "LHL.Interp.Fast" || s == "LHL.Interp.Program" ||
  (s.startsWith "LHL.Examples" && s != "LHL.Examples.Programs") ||
  other.any fun o => s.startsWith s!"LHL.{o}."

elab "#arm_closure " arm:str : command => do
  let env ← getEnv
  let a ← readArm arm.getString
  for r in [a.scope, `LHL.Examples.Programs] do
    let c := closure env r
    let lhl := c.filter isLHL
    for m in lhl do
      if outsideArm arm.getString m then logError m!"{r} reaches {m}, outside the arm"
    logInfo m!"closure of {r}: {lhl.toList}; \
      other modules all in Init or Lean: {(c.filter (!isLHL ·)).all fun m =>
        (`Init).isPrefixOf m || (`Lean).isPrefixOf m || (`Std).isPrefixOf m}"

elab "#arm_forbidden_list " arm:str : command => do
  let env ← getEnv
  let a ← readArm arm.getString
  let mut expected : Array Name := #[]
  for (n, _) in env.constants.toList do
    if (`LHL.BigStep).isPrefixOf n then expected := expected.push n
  expected := expected ++ #[`LHL.Safe, `LHL.Safe.eq_1, `LHL.Safe.eq_def,
    `LHL.ExactContracts, `LHL.ExactContracts.eq_1, `LHL.ExactContracts.eq_def]
  let missing := expected.filter (!a.forbidden.contains ·)
  let extra := a.forbidden.filter (!expected.contains ·)
  unless missing.isEmpty && extra.isEmpty do
    logError m!"arms/{arm.getString}.json: missing {missing.toList}, extra {extra.toList}"
  logInfo m!"arms/{arm.getString}.json: {a.forbidden.size} forbidden constants, \
    as the core defines them: {missing.isEmpty && extra.isEmpty}"

/-- Theorems written in the source of module `m`. -/
def sourceTheorems (m : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if moduleOf env n == some m && (← findDeclarationRanges? n).isSome then
        out := out.push n
  return out.qsort Name.lt

def mentions (forbidden : Array Name) (e : Expr) : Bool :=
  (e.find? fun e => e.isConst && forbidden.contains e.constName!).isSome

/-- `t` assumes something semantic: it mentions a forbidden constant other
    than through a `BigStep` run at its head. -/
def isSemanticAssumption (forbidden : Array Name) (t : Expr) : MetaM Bool := do
  let runFamily := forbidden.filter fun n => (`LHL.BigStep).isPrefixOf n
  let others := forbidden.filter fun n => !(`LHL.BigStep).isPrefixOf n
  if mentions others t then return true
  forallTelescope t fun ys body => do
    for y in ys do
      if mentions runFamily (← inferType y) then return true
    -- the head may be a run; anything else mentioning `BigStep` is not
    if body.isAppOf `LHL.BigStep then
      return body.getAppArgs.any (mentions runFamily)
    return mentions runFamily body

elab "#arm_hypotheses " arm:str : command => do
  let env ← getEnv
  let a ← readArm arm.getString
  let mut count : Nat := 0
  let mut bad := #[]
  for m in (closure env a.scope).filter isLHL do
    if m == `LHL.Core || m == `LHL.Interp.Sound then continue
    for n in ← sourceTheorems m do
      let some ci := env.find? n | continue
      count := count + 1
      let hit ← liftTermElabM <| forallTelescope ci.type fun xs _ => do
        for x in xs do
          if ← isSemanticAssumption a.forbidden (← inferType x) then return true
        return false
      if hit then bad := bad.push n
  logInfo m!"{count} theorems in the scope (outside Core and Interp.Sound); \
    with a semantic assumption: {bad.toList}"

/-- Follow the constants reached from `root` through the constants of
    `own`; return the `LHL` constants of modules outside `allowed`, and
    the forbidden constants mentioned by `own`'s constants. -/
partial def refCheck (env : Environment) (allowed forbidden : Array Name) (own : Option Name)
    (root : Name) : Array Name × Array Name := Id.run do
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut layer := #[]
  let mut forb := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let m := homeOf env n
    if m == own || m.isNone then
      for c in ci.getUsedConstantsAsSet do
        if forbidden.contains c && !forb.contains c then forb := forb.push c
        todo := todo.push c
    else if let some m := m then
      if isLHL m && !allowed.contains m then layer := layer.push n
  return (layer.qsort Name.lt, forb.qsort Name.lt)

syntax "#arm_check_refs " str ident "[" ident,* "]" : command

elab_rules : command
  | `(#arm_check_refs $arm:str $own:ident [$refs,*]) => do
    let env ← getEnv
    let a ← readArm arm.getString
    let allowed := allowedModules env a
    let own := own.getId
    for imp in closure env own do
      if isLHL imp && imp != own && !allowed.contains imp then
        logError m!"{own} imports {imp}, outside the arm"
    let mut count : Nat := 0
    for r in refs.getElems do
      let r := r.getId
      unless env.contains r do throwError "missing reference {r}"
      let (layer, forb) := refCheck env allowed a.forbidden (some own) r
      unless layer.isEmpty do logError m!"{r}: layer VIOLATION {layer.toList}"
      unless forb.isEmpty do logError m!"{r}: forbidden constants {forb.toList}"
      count := count + 1
    logInfo m!"{count} references checked"

elab "#arm_check_local " arm:str id:ident : command => do
  let env ← getEnv
  let a ← readArm arm.getString
  let r ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (layer, forb) := refCheck env (allowedModules env a) a.forbidden none r
  logInfo m!"{r}: layer violations {layer.toList}; mentions forbidden constants: \
    {!forb.isEmpty} (LHL.BigStep: {forb.contains `LHL.BigStep}, LHL.Safe: {forb.contains `LHL.Safe})"

end LHL.Tests.ArmScope
