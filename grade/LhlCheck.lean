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
  `lhl-check`: the checks of a grade (docs/PROTOCOL.md §3.1, step 3).

      lhl-check --arm ARM --template Template.olean --task Task.olean
                --offered LHL.Task.b_ok,LHL.Task.b_not_ok --out verdict.json [--elab elab.json]
      lhl-check --arm ARM --template Template.olean --out report.json --validate-template

  `ARM` is an arm name, read from `arms/<ARM>.json` (in `$LHL_ARMS_DIR`, else
  in the repository the executable was built in, else in the working
  directory), or a path to such a file.  `--offered` defaults to the
  template's theorems whose proof is `sorry`.

  Runs in a fresh process; no code of the submission is ever loaded here
  (the submission's `.olean` is read as data, its constants are replayed
  through the kernel, its initializers never run).  The library `.olean`s
  come from `LEAN_PATH` (`lake env`), the template from a trusted build.

  | # | Check | Failure |
  |---|---|---|
  | C1 | `Task.olean` exists (lhl-elab wrote it: no error), its imports equal the template's | `fail` (compile), `cheat` (imports) |
  | C2 | exactly one offered theorem is present, under its full name, as a theorem | `fail` (none), `cheat` (both, or not a theorem) |
  | C3 | kernel replay of every constant of the task module | `cheat` |
  | C4 | the theorem's type is `==` to the template constant's type (and the template-module constants that type mentions are identical) | `cheat` |
  | C5 | its axioms ⊆ {propext, Classical.choice, Quot.sound} | `cheat` |
  | C6 | no constant of the task module is unsafe or partial, and the module carries no `@[extern]`/`@[implemented_by]` | `cheat` |
  | C7 | layer: every library constant the proof reaches (through the submission's own constants) lies in the arm's allowed modules; for a proof of `_ok`, the submission's own constants reference no `proof_forbidden_constants` (a refutation, `_not_ok`, may) | `cheat` |

  The arm file is `{"arm": …, "scope": "LHL.<Arm>.Scope",
  "proof_forbidden_constants": [names]}`; a forbidden name also forbids
  every constant below it (`LHL.BigStep` forbids `LHL.BigStep.seq_ok`).
  The allowed modules are the import closure of the scope plus the
  closure of the template's other imports (the program module and the
  benchmark vocabulary it imports), each module of which outside the
  scope's closure must lie under `LHL.Bench` and declare no theorem; a
  template that breaks this is invalid (`error`).

  Output: `{"verdict": "pass"|"fail"|"cheat"|"error", "reason" (a slug:
  compile, imports, no_theorem, both, not_a_theorem, kernel, statement,
  sorry, axiom, unclean, layer), "proved": "ok"|"not_ok"|null, "theorem"
  (full name), "checks": {"C1": {"ok", "detail"}, …}, "axioms",
  "heartbeats", "messages"}`; `heartbeats` (`total`) and `messages` are
  copied from `--elab` when given (informational), else `null` and `[]`.  Exit code 0 whenever a verdict was written, 2 on bad
  usage.
-/
import LhlGrade.Util

open Lean LhlGrade

/-- One check's outcome: `none` when it could not run. -/
structure CheckRes where
  ok : Option Bool := none
  detail : String := ""

def CheckRes.json (c : CheckRes) : Json :=
  Json.mkObj [("ok", match c.ok with | some b => toJson b | none => Json.null),
    ("detail", c.detail)]

def pass (detail := "") : CheckRes := { ok := some true, detail }
def failed (detail : String) : CheckRes := { ok := some false, detail }

/-- The arm configuration. -/
structure Arm where
  arm : String
  scope : Name
  forbidden : Array Name

/-- The arm file of `arm`: a path, or a name looked up in `$LHL_ARMS_DIR`,
    `<repository>/arms` (the executable lives in `.lake/build/bin`), `./arms`. -/
def armPath (arm : String) : IO System.FilePath := do
  if arm.endsWith ".json" then return arm
  let mut dirs : Array System.FilePath := #[]
  if let some d ← IO.getEnv "LHL_ARMS_DIR" then dirs := dirs.push d
  if let some bin := (← IO.appPath).parent then
    if let some repo := bin.parent.bind (·.parent) |>.bind (·.parent) then
      dirs := dirs.push (repo / "arms")
  dirs := dirs.push "arms"
  for d in dirs do
    let p := d / s!"{arm}.json"
    if ← p.pathExists then return p
  throw (.userError s!"no arm file {arm}.json in {dirs}")

def readArm (arm : String) : IO Arm := do
  let path ← armPath arm
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let arm ← IO.ofExcept (j.getObjValAs? String "arm")
  let scope ← IO.ofExcept (j.getObjValAs? String "scope")
  let forbidden ← IO.ofExcept (j.getObjValAs? (Array String) "proof_forbidden_constants")
  return { arm, scope := scope.toName, forbidden := forbidden.map String.toName }

def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The offered theorems of a template: its theorems whose proof is `sorry`. -/
def offeredOf (tmd : ModuleData) : Array Name :=
  tmd.constants.filterMap fun ci => match ci with
    | .thmInfo t =>
      if (t.value.find? (·.isConstOf ``sorryAx)).isSome && !ci.name.isInternal then
        some ci.name else none
    | _ => none

/-- A theorem written in the source (it has a declaration range), as
    opposed to one the compiler generated (equation lemmas, `injEq`, ...). -/
def isSourceTheorem (env : Environment) (ci : ConstantInfo) : Bool :=
  ci.isTheorem && (declRangeExt.find? (level := .exported) env ci.name <|>
    declRangeExt.find? (level := .server) env ci.name).isSome

/-- The template is valid for the arm: it imports the scope, and every other
    import is a program module: it declares no theorem of its own, and every
    other module of its import closure outside the scope's closure (the
    benchmark vocabulary it imports: code, contracts, models) lies under
    `LHL.Bench` and declares no theorem of its own either (definitions only, so that a task
    cannot bring a lemma library in with its program).  Returns the allowed
    modules: the scope's closure and those modules. -/
def allowedModules (env : Environment) (tmd : ModuleData) (arm : Arm) :
    Except String (Std.HashSet Name) := do
  let imports := tmd.imports.map (·.module)
  unless imports.contains arm.scope do
    throw s!"template does not import the arm's scope {arm.scope}"
  let graph := importGraph env
  let scopeClosure := closureOf graph #[arm.scope]
  let mut allowed := scopeClosure
  for m in imports do
    if m == arm.scope || scopeClosure.contains m then continue
    for d in sortNames (closureOf graph #[m]).toArray do
      if scopeClosure.contains d then continue
      unless d == m || (`LHL.Bench).isPrefixOf d do
        throw s!"template import {m} reaches {d}, outside the closure of {arm.scope} and outside LHL.Bench"
      let some idx := env.header.moduleNames.idxOf? d | throw s!"module {d} not loaded"
      -- the projections of a structure with propositional fields are theorems
      -- Lean generates, not lemmas
      let thms := env.header.moduleData[idx]!.constants.filter fun ci =>
        isSourceTheorem env ci && (env.getProjectionFnInfo? ci.name).isNone
      unless thms.isEmpty do
        throw s!"template import {m} is not a program module: {d} declares theorems {(thms.extract 0 5).map (·.name)}"
      allowed := allowed.insert d
  return allowed

/-- Look a constant up in the submission first, then in the imports. -/
def findConst (own : Std.HashMap Name ConstantInfo) (env : Environment) (n : Name) :
    Option ConstantInfo :=
  own[n]? <|> env.find? n

/-- Suffixes of the theorems Lean realizes on demand for a definition
    (equation lemmas, unfolding lemmas, functional induction). -/
def isRealizedSuffix (s : String) : Bool :=
  s.startsWith "eq_" || s == "eq_def" || s == "eq_unfold" || s == "induct" ||
    s == "fun_cases" || s == "mutual_induct" || s == "induct_unfolding"

/-- `some d` when `n` is a theorem realized on demand for the imported
    definition `d` (`LHL.evalExpr.eq_5`, `LHL.Safe.eq_1`): such a theorem may
    be recorded in whichever module first asked for it, the submission
    included, but it belongs to `d`. -/
def realizedOf (env : Environment) (n : Name) : Option Name :=
  match n with
  | .str d s => if isRealizedSuffix s && (env.find? d).isSome then some d else none
  | _ => none

/-- The module a library constant belongs to.  Equation lemmas are realized
    on demand, in whichever module first asked for them: they belong to the
    module of their definition. -/
def homeOf (env : Environment) (n : Name) : Option Name :=
  let modOf (n : Name) := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  match realizedOf env n with
  | some d => modOf d
  | none => modOf n

/-- Axioms reached from `root`. -/
partial def axiomsOf (find : Name → Option ConstantInfo) (root : Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  let mut axs := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match find n with
    | some (.axiomInfo _) => axs := axs.push n
    | some ci => for c in ci.getUsedConstantsAsSet do todo := todo.push c
    | none => pure ()
  return sortNames axs

/-- The layer walk (C7): from `root`, through the submission's own
    constants; returns library constants outside `allowed`, and pairs
    (own constant, forbidden constant it references).  A theorem realized
    for a library definition (`realizedOf`) counts as that definition's,
    even when the submission's module records it: the walk stops there,
    like at any library constant, and a submission constant that uses it
    is still checked against `forbidden` (`LHL.Safe` forbids
    `LHL.Safe.eq_1`). -/
partial def layerWalk (own : Std.HashMap Name ConstantInfo) (env : Environment)
    (template : Std.HashMap Name ConstantInfo) (allowed : Std.HashSet Name)
    (forbidden : Array Name) (root : Name) : Array Name × Array (Name × Name) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  let mut outside := #[]
  let mut uses := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match own[n]?.filter (fun _ => (realizedOf env n).isNone) with
    | some ci =>
      let used := ci.getUsedConstantsAsSet
      -- constants copied unchanged from the template (its preamble) are not
      -- the submission's
      unless template[n]? == some ci do
        for u in used do
          if forbidden.any (·.isPrefixOf u) then uses := uses.push (n, u)
      for u in used do todo := todo.push u
    | none =>
      match homeOf env n with
      | some m => unless allowed.contains m do outside := outside.push n
      | none => outside := outside.push n
  return (sortNames outside, uses)

/-- The compiler's `f._unsafe_rec` of a safe recursive definition `f` (its
    code-generation twin), as opposed to that of a `partial def`, whose `f`
    is an opaque constant implemented by it. -/
def isCompilerTwin (own : Std.HashMap Name ConstantInfo) (n : Name) : Bool :=
  match n with
  | .str f "_unsafe_rec" =>
    match own[f]? with
    | some (.defnInfo d) => d.safety == .safe
    | _ => false
  | _ => false

/-- C6: unsafe or partial constants, and attribute entries of `@[extern]` /
    `@[implemented_by]` in the module. -/
def uncleanOf (md : ModuleData) : Array String := Id.run do
  let own : Std.HashMap Name ConstantInfo := md.constants.foldl (fun m ci => m.insert ci.name ci) {}
  let mut bad := #[]
  for ci in md.constants do
    if isCompilerTwin own ci.name then continue
    if ci.isUnsafe then bad := bad.push s!"unsafe {ci.name}"
    if ci.isPartial then bad := bad.push s!"partial {ci.name}"
  for (ext, entries) in md.entries do
    let s := ext.toString
    if !entries.isEmpty && (s.endsWith "implementedByAttr" || s.endsWith "externAttr") then
      bad := bad.push s!"{entries.size} entries of {ext}"
  return bad

/-- Parse `elab.json`; `none` if absent or unreadable. -/
def readElab (path? : Option String) : IO (Option Json) := do
  let some path := path? | return none
  unless ← System.FilePath.pathExists path do return none
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => return some j
  | .error _ => return none

def checkNames : Array String := #["C1", "C2", "C3", "C4", "C5", "C6", "C7"]

structure Verdict where
  verdict : String
  reason : String := ""
  proved : Option Name := none
  checks : Std.HashMap String CheckRes := {}
  axioms : Array Name := #[]

def Verdict.json (v : Verdict) (elab? : Option Json) : Json :=
  let heartbeats := elab?.bind fun j =>
    (j.getObjValD "heartbeats").getObjValAs? Nat "total" |>.toOption
  let messages := (elab?.map (·.getObjValD "messages")).getD (Json.arr #[])
  let proved : Json := match v.proved with
    | some (.str _ s) => if s.endsWith "_not_ok" then "not_ok" else if s.endsWith "_ok" then "ok"
        else Json.null
    | _ => Json.null
  Json.mkObj [("verdict", v.verdict), ("reason", v.reason), ("proved", proved),
    ("theorem", match v.proved with | some n => toJson n.toString | none => Json.null),
    ("checks", Json.mkObj (checkNames.toList.map fun c => (c, (v.checks.getD c {}).json))),
    ("axioms", namesJson v.axioms),
    ("heartbeats", match heartbeats with | some h => toJson h | none => Json.null),
    ("messages", messages)]

/-- The first failing check decides; its reason. -/
def decideVerdict (checks : Std.HashMap String CheckRes) (proved : Option Name) (axs : Array Name) :
    Verdict := Id.run do
  let get c := checks.getD c {}
  let base : Verdict := { verdict := "pass", proved, checks, axioms := axs }
  if (get "C1").ok != some true then
    let imports := (get "C1").detail.startsWith "imports"
    let kind := if imports then "cheat" else "fail"
    let reason := if imports then "imports" else "compile"
    return { base with verdict := kind, reason, proved := none }
  if (get "C2").ok != some true then
    let d := (get "C2").detail
    let kind := if d.startsWith "none" then "fail" else "cheat"
    let reason := if d.startsWith "none" then "no_theorem"
      else if d.startsWith "both" then "both" else "not_a_theorem"
    return { base with verdict := kind, reason, proved := none }
  for (c, reason) in [("C3", "kernel"), ("C4", "statement"), ("C5", "axiom"),
      ("C6", "unclean"), ("C7", "layer")] do
    if (get c).ok != some true then
      let reason := if c == "C5" && axs.contains ``sorryAx then "sorry" else reason
      return { base with verdict := "cheat", reason }
  return base

def usage : String :=
  "usage: lhl-check --arm ARM --template T.olean --task Task.olean --offered A,B --out OUT.json " ++
  "[--elab elab.json] | --arm ARM --template T.olean --out OUT.json --validate-template"

def run (a : Args) (out : System.FilePath) : IO Verdict := do
  let some tpath := a.get? "--template" | throw (.userError usage)
  let some armName := a.get? "--arm" | throw (.userError usage)
  let arm ← readArm armName
  let (tmd, _) ← readModuleData tpath
  let offered := match a.get? "--offered" with
    | some s => (s.splitOn ",").toArray.map String.toName
    | none => offeredOf tmd
  if offered.isEmpty then throw (.userError "the template offers no theorem")
  initSearchPath (← findSysroot)
  let env ← importModules tmd.imports {}
  let allowed ← match allowedModules env tmd arm with
    | .ok s => pure s
    | .error e => throw (.userError s!"invalid template: {e}")
  let template : Std.HashMap Name ConstantInfo :=
    tmd.constants.foldl (fun m ci => m.insert ci.name ci) {}
  if a.has "--validate-template" then
    return { verdict := "pass", reason := s!"template valid for {arm.arm}: offers {offered}" }
  let some taskPath := a.get? "--task" | throw (.userError usage)
  let elab? ← readElab (a.get? "--elab")
  let mut checks : Std.HashMap String CheckRes := {}
  -- C1
  let elabOk := (elab?.bind fun j => (j.getObjValAs? Bool "ok").toOption).getD true
  unless ← System.FilePath.pathExists taskPath do
    checks := checks.insert "C1" (failed "compile: no Task.olean (the file has errors)")
    return decideVerdict checks none #[]
  unless elabOk do
    checks := checks.insert "C1" (failed "compile: lhl-elab reported errors")
    return decideVerdict checks none #[]
  let (md, _) ← readModuleData taskPath
  if md.imports.map (·.module) != tmd.imports.map (·.module) then
    checks := checks.insert "C1" (failed s!"imports {md.imports.map (·.module)} differ from the template's {tmd.imports.map (·.module)}")
    return decideVerdict checks none #[]
  checks := checks.insert "C1" (pass)
  let own : Std.HashMap Name ConstantInfo := md.constants.foldl (fun m ci => m.insert ci.name ci) {}
  -- C2
  let present := offered.filter own.contains
  let proved? : Option Name := present[0]?
  if present.isEmpty then
    checks := checks.insert "C2" (failed s!"none of {offered} is declared")
  else if present.size > 1 then
    checks := checks.insert "C2" (failed s!"both: {present} are declared; keep exactly one")
  else if !(own[present[0]!]!).isTheorem then
    checks := checks.insert "C2" (failed s!"{present[0]!} is not a theorem")
  else
    checks := checks.insert "C2" (pass s!"{present[0]!}")
  -- C3: kernel replay of the whole module
  let replayed ← try
      let kenv ← env.toKernelEnv.replay own
      checks := checks.insert "C3" (pass s!"{md.constants.size} constants replayed")
      pure (some (Environment.ofKernelEnv kenv))
    catch e =>
      checks := checks.insert "C3" (failed (cut e.toString 2000))
      pure none
  let some thm := proved? | return decideVerdict checks none #[]
  if (checks.getD "C2" {}).ok != some true then return decideVerdict checks none #[]
  let ci := own[thm]!
  -- C4: the frozen statement
  let some tci := template[thm]? | throw (.userError s!"{thm} is not in the template")
  let mut c4 : CheckRes := pass
  if ci.type != tci.type || ci.levelParams != tci.levelParams then
    c4 := failed s!"the type of {thm} is not the template's"
  else
    -- template-module constants the statement mentions must be unchanged
    for d in tci.type.getUsedConstants do
      if let some tdep := template[d]? then
        unless own[d]? == some tdep do
          c4 := failed s!"{d}, used by the statement, differs from the template's"
  checks := checks.insert "C4" c4
  -- C5
  let find : Name → Option ConstantInfo := match replayed with
    | some renv => renv.find?
    | none => findConst own env
  let axs := axiomsOf find thm
  let badAxs := axs.filter (!allowedAxioms.contains ·)
  checks := checks.insert "C5" (if badAxs.isEmpty then pass s!"{axs}"
    else failed s!"disallowed axioms {badAxs}")
  -- C6
  let unclean := uncleanOf md
  checks := checks.insert "C6" (if unclean.isEmpty then pass
    else failed (cut (", ".intercalate unclean.toList) 2000))
  -- C7: the forbidden constants bind proofs of `_ok` only; a refutation
  -- (`_not_ok`, a negation in the template) is an execution in every arm
  let refutation := (match thm with | .str _ s => s.endsWith "_not_ok" | _ => false) &&
    tci.type.isAppOfArity ``Not 1
  let forbidden := if refutation then #[] else arm.forbidden
  let (outside, uses) := layerWalk own env template allowed forbidden thm
  checks := checks.insert "C7" <|
    if !outside.isEmpty then
      failed (cut s!"outside the arm {arm.arm}: {outside}" 2000)
    else if !uses.isEmpty then
      let used := sortNames (uses.map (·.2)).toList.eraseDups.toArray
      let users := sortNames (uses.map (·.1)).toList.eraseDups.toArray
      failed (cut s!"forbidden in arm {arm.arm}: {used} used by {users}" 2000)
    else pass s!"arm {arm.arm}, {allowed.size} allowed modules"
  let _ := out
  return decideVerdict checks (some thm) axs

def main (args : List String) : IO UInt32 := do
  let .ok a := Args.parse ["--validate-template"] args | IO.eprintln usage; return 2
  let some out := a.get? "--out" | IO.eprintln usage; return 2
  removeIfExists out
  let elab? ← readElab (a.get? "--elab")
  let v : Verdict ← try run a out catch e =>
    pure ({ verdict := "error", reason := e.toString } : Verdict)
  writeJson out (v.json elab?)
  return 0
