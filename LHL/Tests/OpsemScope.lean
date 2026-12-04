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
  The opsem arm has no semantic lemma library: checks, by modules.

  1. `#opsem_closure`: the import closure of the arm's scope module
     `LHL.Opsem.Scope` and of the example programs `LHL.Examples.Programs`.
     Expected: `LHL.Core`, `LHL.Notation`, `LHL.Interp.Sound`,
     `LHL.Lib.Data` (and `Init`); in particular no `LHL.Lib.Eval`,
     `LHL.Interp.Complete`, `Fast`, `Program`, `Wf`, `WfCheck`,
     `Examples.SafeRules` or logic layer.
  2. `#opsem_scope_theorems`: every theorem written in the source of those
     modules.  Expected: none in `Core`; the seven `rfl` lemmas unfolding the
     arithmetic notation in `Notation`; the refutation API in
     `Interp.Sound`.  For the shared data lemmas `LHL.Lib.Data`: their
     number, and those whose statement or proof mentions the semantics
     (`evalExpr`, `evalBExpr`, `evalArgs`, the `BigStep` family, `Safe`,
     `IsEntryState`, `Holds`, `ProcHolds`, `calleeEntry`, `assignParams`):
     none.
  3. `#opsem_polarity`: every theorem of `LHL.Interp.Sound` concludes
     `BigStep …`, `¬ Holds …` or `¬ ProcHolds …`.  Since `BigStep` and
     `IsEntryState` occur in `Holds` only as hypotheses, such a lemma
     produces executions: it can refute, never help prove a `Holds`.
  4. `#opsem_check_refs`: a layer check on the reference proofs
     (`LHL/Opsem/Examples*.lean`, `LHL/Opsem/Worked.lean`): following every constant their proof
     terms reach, through the helper lemmas of their own file, every `LHL`
     constant outside the file comes from a module of the closure (1).
  5. Negative tests: proofs through `LHL.Examples.SafeRules` and through
     the interpreter's completeness (`LHL.Interp.Complete`) are flagged.
-/
import LHL.Opsem.Examples
import LHL.Examples.SafeRules
import LHL.Interp
import Lean

namespace LHL.Tests.OpsemScope

open Lean Elab Command Meta

/-- Name of the module that declares `n`, if imported. -/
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

/-- The roots of the arm: the scope module, and the programs a task is about. -/
def armRoots : List Name := [`LHL.Opsem.Scope, `LHL.Examples.Programs]

/-- The modules a reference may draw from. -/
def armModules (env : Environment) : Array Name :=
  (armRoots.toArray.flatMap (closure env)).qsort Name.lt |>.toList.eraseDups.toArray

def isLHL (m : Name) : Bool := (`LHL).isPrefixOf m

elab "#opsem_closure" : command => do
  let env ← getEnv
  for r in armRoots do
    let c := closure env r
    let lhl := c.filter isLHL
    let other := c.filter (!isLHL ·)
    logInfo m!"closure of {r}: {lhl.toList}; \
      other modules all in Init: {other.all ((`Init).isPrefixOf ·)}"

/-- Theorems written in the source (with a declaration range) of module `m`. -/
def sourceTheorems (m : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if moduleOf env n == some m && (← findDeclarationRanges? n).isSome then
        out := out.push n
  return out.qsort Name.lt

/-- The semantic constants: what the data lemmas must not mention. -/
def semanticConstants (env : Environment) : Array Name := Id.run do
  let mut out := #[``LHL.evalExpr, ``LHL.evalBExpr, ``LHL.evalArgs, ``LHL.Safe,
    ``LHL.IsEntryState, ``LHL.Holds, ``LHL.ProcHolds, ``LHL.calleeEntry, ``LHL.assignParams]
  for (n, _) in env.constants.toList do
    if (`LHL.BigStep).isPrefixOf n then out := out.push n
  return out

elab "#opsem_scope_theorems" : command => do
  let env ← getEnv
  let sem := semanticConstants env
  for m in (armModules env).filter isLHL do
    let ts ← sourceTheorems m
    if m == `LHL.Lib.Data then
      let bad := ts.filter fun n => match env.find? n with
        | some ci => ci.getUsedConstantsAsSet.toList.any sem.contains ||
            (ci.type.find? fun e => e.isConst && sem.contains e.constName!).isSome
        | none => false
      logInfo m!"{m}: {ts.size} theorems; mentioning the semantics: {bad.toList}"
    else
      logInfo m!"{m}: {ts.toList}"

elab "#opsem_polarity" : command => do
  let env ← getEnv
  let mut bad := #[]
  let ts ← sourceTheorems `LHL.Interp.Sound
  for n in ts do
    let some ci := env.find? n | continue
    let ok ← liftTermElabM <| forallTelescope ci.type fun _ concl => do
      let concl := concl.consumeMData
      if concl.isAppOf ``LHL.BigStep then return true
      match concl.not? with
      | some p => return p.isAppOf ``LHL.Holds || p.isAppOf ``LHL.ProcHolds
      | none => return false
    unless ok do bad := bad.push n
  logInfo m!"{ts.size} theorems of LHL.Interp.Sound; not concluding BigStep, ¬ Holds or \
    ¬ ProcHolds: {bad.toList}"

/-- The module a constant belongs to.  Equation lemmas (`evalExpr.eq_5`)
    are realized on demand, in whichever module first asks for them, so
    they belong to the module of their definition. -/
def homeOf (env : Environment) (n : Name) : Option Name :=
  match n with
  | .str p s =>
    if (s.startsWith "eq_" || s == "eq_def") && env.contains p then moduleOf env p
    else moduleOf env n
  | _ => moduleOf env n

/-- Follow the constants reached from `root`: through the constants of
    `own` (the reference's module, or the current file), stopping at
    non-`LHL` constants and at constants of the `allowed` modules.  Returns
    the reached `LHL` constants of other modules (violations). -/
partial def layerCheck (env : Environment) (allowed : Array Name) (own : Option Name)
    (root : Name) : Array Name := Id.run do
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut bad := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let m := homeOf env n
    if m == own || m.isNone then
      for c in ci.getUsedConstantsAsSet do todo := todo.push c
    else if let some m := m then
      if isLHL m && !allowed.contains m then bad := bad.push n
  return bad.qsort Name.lt

/-- The reference theorems, by module. -/
def references : List (Name × List Name) := [
  (`LHL.Opsem.ExamplesStraight, [`LHL.Opsem.Examples.Straight.svSafe_holds,
    `LHL.Opsem.Examples.Straight.counter_holds, `LHL.Opsem.Examples.Straight.vacuous_holds]),
  (`LHL.Opsem.ExamplesLoop, [`LHL.Opsem.Examples.Loop.arrayMax_holds]),
  (`LHL.Opsem.ExamplesRec, [`LHL.Opsem.Examples.Rec.fact_holds,
    `LHL.Opsem.Examples.Rec.factMain_holds]),
  (`LHL.Opsem.ExamplesProc, [`LHL.Opsem.Examples.Proc.clamp_holds,
    `LHL.Opsem.Examples.Proc.clampProg_holds]),
  (`LHL.Opsem.ExamplesBytes, [`LHL.Opsem.Examples.Bytes.write32_holds,
    `LHL.Opsem.Examples.Bytes.bytesProg_holds]),
  (`LHL.Opsem.ExamplesRefute, [`LHL.Opsem.Examples.Refute.svBug_not_holds,
    `LHL.Opsem.Examples.Refute.arrayMaxBuggy_not_holds,
    `LHL.Opsem.Examples.Refute.divProg_not_holds,
    `LHL.Opsem.Examples.Refute.noValProg_not_holds]),
  (`LHL.Opsem.Worked, [`LHL.Opsem.Worked.program_holds])]

elab "#opsem_check_refs" : command => do
  let env ← getEnv
  let allowed := armModules env
  let mut count : Nat := 0
  for (own, roots) in references do
    -- the reference's own imports stay inside the arm
    for imp in closure env own do
      if isLHL imp && imp != own && !allowed.contains imp then
        logError m!"{own} imports {imp}, outside the arm"
    for r in roots do
      unless env.contains r do throwError "missing reference {r}"
      let bad := layerCheck env allowed (some own) r
      unless bad.isEmpty do logError m!"{r}: VIOLATION {bad.toList}"
      count := count + 1
  logInfo m!"{count} references checked"

/-- The check on a theorem of this file (negative tests). -/
elab "#opsem_check_local " id:ident : command => do
  let env ← getEnv
  let r ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  logInfo m!"{r}: violations {(layerCheck env (armModules env) none r).toList}"

/-! ## Negative tests -/

open LHL in
/-- Uses `safe_skip` of `LHL.Examples.SafeRules`. -/
theorem uses_safeRules : Holds ⟨fun _ => True, fun _ _ => True⟩
    { ints := [], arrays := [], procs := [(⟨"main"⟩, ⟨[], [], .skip⟩)], main := ⟨"main"⟩ } :=
  ⟨_, rfl, fun _ _ _ => LHL.Examples.safe_skip trivial⟩

open LHL LHL.Interp in
/-- Uses the interpreter's completeness (`bigStep_iff_run`): `simp [run]`
    then executes the derivation symbolically, with no inversion at all. -/
theorem uses_completeness : Holds ⟨fun _ => True, fun _ _ => True⟩
    { ints := [], arrays := [], procs := [(⟨"main"⟩, ⟨[], [], .skip⟩)], main := ⟨"main"⟩ } := by
  refine ⟨_, rfl, fun σ _ _ o ho => ?_⟩
  obtain ⟨n, hs, hs', h⟩ := bigStep_iff_run.mp ho
  cases n with
  | zero => simp [run] at h
  | succ n =>
    simp [run] at h
    exact ⟨_, h.1.symm, trivial⟩

end LHL.Tests.OpsemScope

open LHL.Tests.OpsemScope

/--
info: closure of LHL.Opsem.Scope: [LHL.Core,
 LHL.Notation,
 LHL.Interp.Sound,
 LHL.Lib.Data,
 LHL.Opsem.Scope]; other modules all in Init: true
---
info: closure of LHL.Examples.Programs: [LHL.Core, LHL.Notation, LHL.Examples.Programs]; other modules all in Init: true
-/
#guard_msgs in
#opsem_closure

/--
info: LHL.Core: []
---
info: LHL.Notation: [LHL.Expr.add_def,
 LHL.Expr.div_def,
 LHL.Expr.mod_def,
 LHL.Expr.mul_def,
 LHL.Expr.neg_def,
 LHL.Expr.ofNat_def,
 LHL.Expr.sub_def]
---
info: LHL.Examples.Programs: []
---
info: LHL.Interp.Sound: [LHL.Interp.not_holds_of_bigStep_error,
 LHL.Interp.not_holds_of_bigStep_post,
 LHL.Interp.not_holds_of_runRefutes,
 LHL.Interp.not_holds_of_run_error,
 LHL.Interp.not_holds_of_run_post,
 LHL.Interp.not_procHolds_of_bigStep_error,
 LHL.Interp.not_procHolds_of_bigStep_post,
 LHL.Interp.not_procHolds_of_runRefutes,
 LHL.Interp.not_procHolds_of_run_error,
 LHL.Interp.not_procHolds_of_run_post,
 LHL.Interp.run?_sound,
 LHL.Interp.run_sound]
---
info: LHL.Lib.Data: 109 theorems; mentioning the semantics: []
---
info: LHL.Opsem.Scope: []
-/
#guard_msgs in
#opsem_scope_theorems

/--
info: 12 theorems of LHL.Interp.Sound; not concluding BigStep, ¬ Holds or ¬ ProcHolds: []
-/
#guard_msgs in
#opsem_polarity

/--
info: 15 references checked
-/
#guard_msgs in
#opsem_check_refs

/--
info: LHL.Tests.OpsemScope.uses_safeRules: violations [LHL.Examples.safe_skip]
-/
#guard_msgs in
#opsem_check_local uses_safeRules

/--
info: LHL.Tests.OpsemScope.uses_completeness: violations [LHL.Interp.bigStep_iff_run]
-/
#guard_msgs in
#opsem_check_local uses_completeness
