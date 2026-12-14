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
  The former `cmd` leaf, and why the benchmarks mean what they meant.

  Before basic commands (`BCmd`), `CCmd` had a leaf `cmd (c : Cmd)`
  holding any sequential command, `seq`, `ite` and `whileDo` included,
  and `CStep` a second copy of the rules for `;`, `if` and `while` on it.
  `Old` below is that syntax and semantics, copied from release commit
  45f09abc98: `CCmd`, `CProgram` and `CProgram.table` of its
  `LHLConc/Syntax.lean`, everything from `Rt` to `CHolds` of its
  `LHLConc/Semantics.lean`, verbatim with their docstrings (`CSpec`,
  which does not mention commands, is the current one); `StepSafe`, `SafeN`, `ValidN`, `Triple`
  and `Valid` of its `RG/Triple.lean` and `ProgramProvable` of its
  `RG/Program.lean` (over the current `Guar`, `Act`, `GAssn`, `Stable`,
  `BodySpec`, `RGTable`, which do not mention commands); and the
  benchmark programs of its `Bench/OnTheFlyGC.lean` and
  `Bench/ParallelQuickSort.lean`, verbatim in its notation (`Old.Bench`;
  their sequential parts, procedures and specifications are unchanged and
  shared).  The current `Bench/` files are byte-identical to 45f09abc98's:
  only `CMD`, now `Cmd.toC`, changed meaning.

  `tr` maps the old syntax to the new: `cmd c` to `c.toC`, every other
  constructor to itself.  On runtime terms it is a lockstep bisimulation
  of the two step relations: each old step is a new step of the
  translation (`step_tr`), each new step of a translation is the
  translation of an old step (`step_tr_inv`), and finished terms
  correspond (`isDone_tr`).  Hence:

  - `reach_iff`, `csafe_iff`: the same outcomes, the same safety;
  - `cholds_iff`: `CHolds` of an old program iff of its translation;
  - `safeN_iff`, `triple_iff`, `valid_iff`, `programProvable_iff`: the
    rely-guarantee triple and the conc-rg task predicate agree too;
  - `Bench.gcCoarse_tr`, `gcFine_tr`, `parallelQuickSort_tr`: the
    translation of each old benchmark program is the new one (`rfl`), so
    each task statement, `CHolds spec P` (conc-opsem) and
    `ProgramProvable spec P` (conc-rg), has the truth value it had
    (`Bench.*_iff`).

  Not imported by the arms' scopes; nothing depends on it.
-/
import LHLConc.RG.Program
import LHLConc.Bench.OnTheFlyGC
import LHLConc.Bench.ParallelQuickSort

namespace LHL.Conc.Tests.Migration

open LHL LHL.Conc

namespace Old

/-! ## The old syntax and semantics (45f09abc98) -/

inductive CCmd where
  | cmd (c : Cmd)
  | seq (c₁ c₂ : CCmd)
  | ite (b : BExpr) (c₁ c₂ : CCmd)
  | whileDo (b : BExpr) (c : CCmd)
  | par (c₁ c₂ : CCmd)
  | atomic (c : Cmd)
  | await (b : BExpr) (c : Cmd)
  deriving DecidableEq, Repr, Inhabited

structure CProgram where
  ints : List GVar
  arrays : List (GAVar × Expr)
  procs : List (PName × Proc)
  locals : List Var
  main : CCmd
  deriving DecidableEq, Repr, Inhabited

def CProgram.table (P : CProgram) : ProcTable :=
  tableOf P.procs

/-! ## Runtime terms -/

/-- A running thread: the command still to run, with the `par` nodes it
    has started and the calls it has entered nested inside. -/
inductive Rt where
  /-- Not yet started. -/
  | src (c : CCmd)
  /-- Running the first part; the command after it is still source. -/
  | seq (r : Rt) (c : CCmd)
  /-- Returned, with a value or without: by `ret`, `retv e`, or an atomic
      block that returned.  Skips the rest of the code, out to the
      enclosing call (which takes the value) or to the end of the thread
      (which drops it). -/
  | ret (mv : Option Int)
  /-- Running a callee.  `ℓ` is the caller's locals, put back when the
      callee ends; `dst = some x` for `x := call p(…)`, which stores the
      returned value in `x`, `none` for `call p(…)`. -/
  | frame (dst : Option Var) (ℓ : Var → Int) (r : Rt)
  /-- Two threads, each with its locals. -/
  | par (ℓ₁ : Var → Int) (r₁ : Rt) (ℓ₂ : Var → Int) (r₂ : Rt)

/-- Finished: fallen off the end, or returned. -/
def Rt.isDone : Rt → Bool
  | .src (.cmd .skip) => true
  | .ret _ => true
  | _ => false

/-- What one step leads to. -/
inductive StepRes where
  /-- The thread goes on as `r`, its view now `σ`. -/
  | next (r : Rt) (σ : State)
  /-- A fault: the whole program ends with it. -/
  | fault (k : Fault)

/-- A step in context: the term changes, a fault passes through. -/
def StepRes.mapRt (f : Rt → Rt) : StepRes → StepRes
  | .next r σ => .next (f r) σ
  | .fault k => .fault k

/-- A branch's step seen from its parent, whose view is `σ`: the parent
    takes the branch's new shared state and keeps its own locals; the
    branch keeps its new locals (`place` puts term and locals back). -/
def StepRes.inPar (σ : State) (place : Rt → (Var → Int) → Rt) : StepRes → StepRes
  | .next r σ' => .next (place r σ'.loc) { glob := σ'.glob, loc := σ.loc }
  | .fault k => .fault k

/-- An atomic block's `BigStep` outcome as one step: fallen off its end,
    returned (the thread then returns), or a fault. -/
def StepRes.ofBigStep : Except Fault Exit → StepRes
  | .ok (.ok σ') => .next (.src (.cmd .skip)) σ'
  | .ok (.ret mv σ') => .next (.ret mv) σ'
  | .error k => .fault k

/-- The end of a call whose callee finished with value `mv` (`none`
    when it fell off its end or ran `ret`) and globals `γ`: the caller
    goes on with `γ` and its own locals `ℓ`, the value stored in `x` for
    `x := call p(…)`; `BigStep`'s `call_ok`, `lcall_ok`, `lcall_noval`. -/
def returnTo (dst : Option Var) (ℓ : Var → Int) (γ : GlobalState)
    (mv : Option Int) : StepRes :=
  match dst, mv with
  | none, _ => .next (.src (.cmd .skip)) { glob := γ, loc := ℓ }
  | some x, some v => .next (.src (.cmd .skip)) { glob := γ, loc := upd ℓ x v }
  | some _, none => .fault .noReturnValue

/-! ## Steps -/

/-- `CStep F r σ res`: the thread `r`, whose view is `σ`, takes one step
    to `res`; `F` is the program's procedure table. -/
inductive CStep (F : ProcTable) : Rt → State → StepRes → Prop where
  -- ### Sequential statements, one at a time, as `BigStep` runs them
  | lassign_ok {x e σ v} :
      evalExpr e σ = .ok v →
      CStep F (.src (.cmd (.lassign x e))) σ (.next (.src (.cmd .skip)) (σ.updLocal x v))
  | lassign_err {x e σ k} :
      evalExpr e σ = .error k →
      CStep F (.src (.cmd (.lassign x e))) σ (.fault k)
  | gassign_ok {gx e σ v} :
      evalExpr e σ = .ok v →
      CStep F (.src (.cmd (.gassign gx e))) σ (.next (.src (.cmd .skip)) (σ.updGVar gx v))
  | gassign_err {gx e σ k} :
      evalExpr e σ = .error k →
      CStep F (.src (.cmd (.gassign gx e))) σ (.fault k)
  | store_ok {ga idx val σ i v} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .ok v →
      0 ≤ i →
      i.toNat < (σ.glob.arrs ga).length →
      CStep F (.src (.cmd (.store ga idx val))) σ
        (.next (.src (.cmd .skip)) (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)))
  | store_oob {ga idx val σ i v} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .ok v →
      ¬ (0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length) →
      CStep F (.src (.cmd (.store ga idx val))) σ (.fault .writeOutOfBounds)
  | store_err_idx {ga idx val σ k} :
      evalExpr idx σ = .error k →
      CStep F (.src (.cmd (.store ga idx val))) σ (.fault k)
  | store_err_val {ga idx val σ i k} :
      evalExpr idx σ = .ok i →
      evalExpr val σ = .error k →
      CStep F (.src (.cmd (.store ga idx val))) σ (.fault k)
  | havocL {x σ} (v : Int) :
      CStep F (.src (.cmd (.havocL x))) σ (.next (.src (.cmd .skip)) (σ.updLocal x v))
  | havocG {gx σ} (v : Int) :
      CStep F (.src (.cmd (.havocG gx))) σ (.next (.src (.cmd .skip)) (σ.updGVar gx v))
  | assert_ok {b σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.cmd (.assert b))) σ (.next (.src (.cmd .skip)) σ)
  | assert_false {b σ} :
      evalBExpr b σ = .ok false →
      CStep F (.src (.cmd (.assert b))) σ (.fault .assertionFailed)
  | assert_err {b σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.cmd (.assert b))) σ (.fault k)
  /-- `assume b` with `b` false has no step in this view (it waits,
      `LANGUAGE.md` C3). -/
  | assume_ok {b σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.cmd (.assume b))) σ (.next (.src (.cmd .skip)) σ)
  | assume_err {b σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.cmd (.assume b))) σ (.fault k)
  | ret {σ} :
      CStep F (.src (.cmd .ret)) σ (.next (.ret none) σ)
  | retv_ok {e σ v} :
      evalExpr e σ = .ok v →
      CStep F (.src (.cmd (.retv e))) σ (.next (.ret (some v)) σ)
  | retv_err {e σ k} :
      evalExpr e σ = .error k →
      CStep F (.src (.cmd (.retv e))) σ (.fault k)
  /-- Enter `p`: the callee runs on `calleeEntry` under a `frame` holding
      the caller's locals. -/
  | call {p args σ vs proc} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      CStep F (.src (.cmd (.call p args))) σ
        (.next (.frame none σ.loc (.src (.cmd proc.body))) (calleeEntry σ.glob proc vs))
  | call_err_args {p args σ k} :
      evalArgs args σ = .error k →
      CStep F (.src (.cmd (.call p args))) σ (.fault k)
  | call_undef {p args σ vs} :
      evalArgs args σ = .ok vs →
      F p = none →
      CStep F (.src (.cmd (.call p args))) σ (.fault .undefinedProcedure)
  | lcall {x p args σ vs proc} :
      evalArgs args σ = .ok vs →
      F p = some proc →
      CStep F (.src (.cmd (.lcall x p args))) σ
        (.next (.frame (some x) σ.loc (.src (.cmd proc.body))) (calleeEntry σ.glob proc vs))
  | lcall_err_args {x p args σ k} :
      evalArgs args σ = .error k →
      CStep F (.src (.cmd (.lcall x p args))) σ (.fault k)
  | lcall_undef {x p args σ vs} :
      evalArgs args σ = .ok vs →
      F p = none →
      CStep F (.src (.cmd (.lcall x p args))) σ (.fault .undefinedProcedure)
  | seq {c₁ c₂ σ} :
      CStep F (.src (.cmd (.seq c₁ c₂))) σ (.next (.seq (.src (.cmd c₁)) (.cmd c₂)) σ)
  | ite_true {b c₁ c₂ σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.cmd (.ite b c₁ c₂))) σ (.next (.src (.cmd c₁)) σ)
  | ite_false {b c₁ c₂ σ} :
      evalBExpr b σ = .ok false →
      CStep F (.src (.cmd (.ite b c₁ c₂))) σ (.next (.src (.cmd c₂)) σ)
  | ite_err {b c₁ c₂ σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.cmd (.ite b c₁ c₂))) σ (.fault k)
  | while_true {b c σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.cmd (.whileDo b c))) σ
        (.next (.seq (.src (.cmd c)) (.cmd (.whileDo b c))) σ)
  | while_false {b c σ} :
      evalBExpr b σ = .ok false →
      CStep F (.src (.cmd (.whileDo b c))) σ (.next (.src (.cmd .skip)) σ)
  | while_err {b c σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.cmd (.whileDo b c))) σ (.fault k)
  -- ### Concurrent control, the same way
  | cseq {c₁ c₂ σ} :
      CStep F (.src (.seq c₁ c₂)) σ (.next (.seq (.src c₁) c₂) σ)
  | cite_true {b c₁ c₂ σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.ite b c₁ c₂)) σ (.next (.src c₁) σ)
  | cite_false {b c₁ c₂ σ} :
      evalBExpr b σ = .ok false →
      CStep F (.src (.ite b c₁ c₂)) σ (.next (.src c₂) σ)
  | cite_err {b c₁ c₂ σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.ite b c₁ c₂)) σ (.fault k)
  | cwhile_true {b c σ} :
      evalBExpr b σ = .ok true →
      CStep F (.src (.whileDo b c)) σ (.next (.seq (.src c) (.whileDo b c)) σ)
  | cwhile_false {b c σ} :
      evalBExpr b σ = .ok false →
      CStep F (.src (.whileDo b c)) σ (.next (.src (.cmd .skip)) σ)
  | cwhile_err {b c σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.whileDo b c)) σ (.fault k)
  -- ### Threads and synchronisation
  /-- Fork: both branches start with a copy of the parent's locals. -/
  | par {c₁ c₂ σ} :
      CStep F (.src (.par c₁ c₂)) σ (.next (.par σ.loc (.src c₁) σ.loc (.src c₂)) σ)
  /-- The whole block in one step, by `BigStep`.  A block with no
      terminating execution from this view has no step in it. -/
  | atomic {c σ o} :
      BigStep F c σ o →
      CStep F (.src (.atomic c)) σ (StepRes.ofBigStep o)
  /-- Only when the guard holds; while it is false there is no step. -/
  | await {b c σ o} :
      evalBExpr b σ = .ok true →
      BigStep F c σ o →
      CStep F (.src (.await b c)) σ (StepRes.ofBigStep o)
  | await_err {b c σ k} :
      evalBExpr b σ = .error k →
      CStep F (.src (.await b c)) σ (.fault k)
  -- ### Contexts
  | seqStep {r c σ res} :
      CStep F r σ res →
      CStep F (.seq r c) σ (res.mapRt (.seq · c))
  | seqDone {c σ} :
      CStep F (.seq (.src (.cmd .skip)) c) σ (.next (.src c) σ)
  /-- A return skips the rest, out to the enclosing call or thread end. -/
  | seqRet {mv c σ} :
      CStep F (.seq (.ret mv) c) σ (.next (.ret mv) σ)
  | frameStep {dst ℓ r σ res} :
      CStep F r σ res →
      CStep F (.frame dst ℓ r) σ (res.mapRt (.frame dst ℓ ·))
  /-- The callee fell off its end: back to the caller, no value. -/
  | frameDone {dst ℓ σ} :
      CStep F (.frame dst ℓ (.src (.cmd .skip))) σ (returnTo dst ℓ σ.glob none)
  /-- The callee returned: back to the caller, with the value if any. -/
  | frameRet {dst ℓ mv σ} :
      CStep F (.frame dst ℓ (.ret mv)) σ (returnTo dst ℓ σ.glob mv)
  | parLeft {ℓ₁ r₁ ℓ₂ r₂ σ res} :
      CStep F r₁ { glob := σ.glob, loc := ℓ₁ } res →
      CStep F (.par ℓ₁ r₁ ℓ₂ r₂) σ (res.inPar σ (fun r ℓ => .par ℓ r ℓ₂ r₂))
  | parRight {ℓ₁ r₁ ℓ₂ r₂ σ res} :
      CStep F r₂ { glob := σ.glob, loc := ℓ₂ } res →
      CStep F (.par ℓ₁ r₁ ℓ₂ r₂) σ (res.inPar σ (fun r ℓ => .par ℓ₁ r₁ ℓ r))
  /-- Join, once both branches have finished: the parent goes on with
      the left branch's locals, the left branch being the parent's own
      continuation (the right one's are dropped). -/
  | parDone {ℓ₁ r₁ ℓ₂ r₂ σ} :
      r₁.isDone = true →
      r₂.isDone = true →
      CStep F (.par ℓ₁ r₁ ℓ₂ r₂) σ (.next (.src (.cmd .skip)) { glob := σ.glob, loc := ℓ₁ })

/-! ## Complete executions -/

/-- `Reach F r σ o`: some execution of `r` from `σ` ends with `o`: a
    final state once the thread has finished, or a fault.  An execution
    that stops with an unfinished thread, or diverges, ends with nothing. -/
inductive Reach (F : ProcTable) : Rt → State → Except Fault State → Prop where
  | done {r σ} :
      r.isDone = true →
      Reach F r σ (.ok σ)
  | step {r σ r' σ' o} :
      CStep F r σ (.next r' σ') →
      Reach F r' σ' o →
      Reach F r σ o
  | fault {r σ k} :
      CStep F r σ (.fault k) →
      Reach F r σ (.error k)

/-- No execution of `r` from `σ` faults, and every one that ends does so
    in a state satisfying `Q`: `Safe` over every interleaving. -/
def CSafe (F : ProcTable) (r : Rt) (σ : State) (Q : State → Prop) : Prop :=
  ∀ o, Reach F r σ o → ∃ σ', o = .ok σ' ∧ Q σ'

/-! ## Programs -/

/-- An entry state of a concurrent program, as `IsEntryState` for a
    sequential one: locals all zero, global scalars arbitrary, and each
    declared array with arbitrary contents and the length its size
    expression evaluates to in those globals (a size that faults, or is
    negative, gives an empty array).  Undeclared arrays are empty. -/
def CProgram.IsEntryState (P : CProgram) (σ : State) : Prop :=
  ∃ (gv : GVar → Int) (contents : GAVar → List Int),
    σ = { glob := { vars := gv, arrs := contents }, loc := fun _ => 0 } ∧
    ∀ ga, (contents ga).length =
      match findSize P.arrays ga with
      | some e =>
          match evalExpr e σ with
          | .ok v => v.toNat
          | .error _ => 0
      | none => 0

/-- `CHolds s P`: from every entry state the precondition admits, no
    interleaving of `main` faults, and every interleaving that ends (all
    threads finished) ends in a state the postcondition relates to the
    entry state. -/
def CHolds (s : CSpec) (P : CProgram) : Prop :=
  ∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ →
    CSafe P.table (.src P.main) σ₀ (s.post σ₀)

/-! ## The old rely-guarantee triple and task predicate (45f09abc98) -/

open LHL.Conc.RG (Act GAssn Guar Stable BodySpec RGTable)

variable {Gh : Type}

def StepSafe (Gu : Act Gh) (S : Rt → Gh → State → Prop) (g : Gh) (σ : State) :
    StepRes → Prop
  | .next r' σ' => ∃ g', Guar Gu g σ g' σ' ∧ S r' g' σ'
  | .fault _ => False

def SafeN (F : ProcTable) (Rl Gu : Act Gh) (Q : GAssn Gh) (R : Option Int → GAssn Gh) :
    Nat → Rt → Gh → State → Prop
  | 0, _, _, _ => True
  | n + 1, r, g, σ =>
      (r = .src (.cmd .skip) → Q g σ) ∧
      (∀ mv, r = .ret mv → R mv g σ) ∧
      (∀ res, CStep F r σ res → StepSafe Gu (SafeN F Rl Gu Q R n) g σ res) ∧
      (r ≠ .src (.cmd .skip) → ∀ g' γ', Rl g σ.glob g' γ' →
        SafeN F Rl Gu Q R n r g' (σ.withGlob γ'))

def ValidN (F : ProcTable) (Γ : RGTable Gh) (n : Nat) : Prop :=
  ∀ p S, Γ p S → ∃ proc, F p = some proc ∧ (∀ mv, Stable S.rely (S.post mv)) ∧
    ∀ g σ, S.pre g σ → SafeN F S.rely S.guar (S.post none) S.post n (.src (.cmd proc.body)) g σ

def Triple (F : ProcTable) (Γ : RGTable Gh) (Rl Gu : Act Gh) (P : GAssn Gh) (C : CCmd)
    (Q : GAssn Gh) (R : Option Int → GAssn Gh) : Prop :=
  Stable Rl P ∧ ∀ n, ValidN F Γ n → ∀ g σ, P g σ → SafeN F Rl Gu Q R (n + 1) (.src C) g σ

def Valid (F : ProcTable) (Γ : RGTable Gh) : Prop :=
  ∀ p S, Γ p S → ∃ proc, F p = some proc ∧ (∀ mv, Stable S.rely (S.post mv)) ∧
    Triple F Γ S.rely S.guar S.pre (.cmd proc.body) (S.post none) S.post

def ProgramProvable (s : CSpec) (P : CProgram) : Prop :=
  ∃ (Gh : Type) (Γ : RGTable Gh) (Rl Gu : Act Gh) (Pm : State → GAssn Gh),
    Valid P.table Γ ∧
    (∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ → ∃ g, Pm σ₀ g σ₀) ∧
    (∀ σ₀, P.IsEntryState σ₀ → s.pre σ₀ →
      Triple P.table Γ Rl Gu (Pm σ₀) P.main (fun _ => s.post σ₀) (fun _ _ => s.post σ₀))

end Old

/-! ## The translation -/

/-- Old syntax to new: `cmd c` is `c.toC`. -/
def tr : Old.CCmd → CCmd
  | .cmd c => c.toC
  | .seq c₁ c₂ => .seq (tr c₁) (tr c₂)
  | .ite b c₁ c₂ => .ite b (tr c₁) (tr c₂)
  | .whileDo b c => .whileDo b (tr c)
  | .par c₁ c₂ => .par (tr c₁) (tr c₂)
  | .atomic c => .atomic c
  | .await b c => .await b c

def trRt : Old.Rt → Rt
  | .src c => .src (tr c)
  | .seq r c => .seq (trRt r) (tr c)
  | .ret mv => .ret mv
  | .frame dst ℓ r => .frame dst ℓ (trRt r)
  | .par ℓ₁ r₁ ℓ₂ r₂ => .par ℓ₁ (trRt r₁) ℓ₂ (trRt r₂)

def trRes : Old.StepRes → StepRes
  | .next r σ => .next (trRt r) σ
  | .fault k => .fault k

def Old.CProgram.tr (P : Old.CProgram) : LHL.Conc.CProgram where
  ints := P.ints
  arrays := P.arrays
  procs := P.procs
  locals := P.locals
  main := Migration.tr P.main

theorem isDone_tr (r : Old.Rt) : (trRt r).isDone = r.isDone := by
  cases r with
  | src c =>
      cases c with
      | cmd c => cases c <;> rfl
      | _ => rfl
  | _ => rfl

theorem trRt_eq_skip {r : Old.Rt} : trRt r = .src (.basic .skip) ↔ r = .src (.cmd .skip) := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  cases r with
  | src c =>
      cases c with
      | cmd c => cases c <;> first | rfl | cases h
      | _ => cases h
  | _ => cases h

theorem trRt_eq_ret {r : Old.Rt} {mv : Option Int} : trRt r = .ret mv ↔ r = .ret mv := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  cases r with
  | ret => cases h; rfl
  | _ => cases h

theorem trRes_mapRt {f : Old.Rt → Old.Rt} {g : Rt → Rt} (hfg : ∀ r, trRt (f r) = g (trRt r))
    (res : Old.StepRes) : trRes (res.mapRt f) = (trRes res).mapRt g := by
  cases res with
  | next r σ => simp only [Old.StepRes.mapRt, trRes, StepRes.mapRt, hfg]
  | fault k => rfl

theorem trRes_inPar {σ : State} {place : Old.Rt → (Var → Int) → Old.Rt}
    {place' : Rt → (Var → Int) → Rt} (h : ∀ r ℓ, trRt (place r ℓ) = place' (trRt r) ℓ)
    (res : Old.StepRes) : trRes (res.inPar σ place) = (trRes res).inPar σ place' := by
  cases res with
  | next r σ' => simp only [Old.StepRes.inPar, trRes, StepRes.inPar, h]
  | fault k => rfl

theorem trRes_ofBigStep (o : Except Fault Exit) :
    trRes (Old.StepRes.ofBigStep o) = StepRes.ofBigStep o := by
  match o with
  | .ok (.ok _) => rfl
  | .ok (.ret _ _) => rfl
  | .error _ => rfl

theorem trRes_returnTo (dst : Option Var) (ℓ : Var → Int) (γ : GlobalState) (mv : Option Int) :
    trRes (Old.returnTo dst ℓ γ mv) = returnTo dst ℓ γ mv := by
  cases dst <;> cases mv <;> rfl

variable {F : ProcTable}

/-- Every old step is a new step of the translation. -/
theorem step_tr {r σ res} (h : Old.CStep F r σ res) : CStep F (trRt r) σ (trRes res) := by
  induction h with
  | lassign_ok hv => exact .lassign_ok hv
  | lassign_err hk => exact .lassign_err hk
  | gassign_ok hv => exact .gassign_ok hv
  | gassign_err hk => exact .gassign_err hk
  | store_ok hi hv h0 hl => exact .store_ok hi hv h0 hl
  | store_oob hi hv hn => exact .store_oob hi hv hn
  | store_err_idx hk => exact .store_err_idx hk
  | store_err_val hi hk => exact .store_err_val hi hk
  | havocL v => exact .havocL v
  | havocG v => exact .havocG v
  | assert_ok hb => exact .assert_ok hb
  | assert_false hb => exact .assert_false hb
  | assert_err hk => exact .assert_err hk
  | assume_ok hb => exact .assume_ok hb
  | assume_err hk => exact .assume_err hk
  | ret => exact .ret
  | retv_ok hv => exact .retv_ok hv
  | retv_err hk => exact .retv_err hk
  | call ha hp => exact .call ha hp
  | call_err_args hk => exact .call_err_args hk
  | call_undef ha hp => exact .call_undef ha hp
  | lcall ha hp => exact .lcall ha hp
  | lcall_err_args hk => exact .lcall_err_args hk
  | lcall_undef ha hp => exact .lcall_undef ha hp
  | seq => exact .seq
  | ite_true hb => exact .ite_true hb
  | ite_false hb => exact .ite_false hb
  | ite_err hk => exact .ite_err hk
  | while_true hb => exact .while_true hb
  | while_false hb => exact .while_false hb
  | while_err hk => exact .while_err hk
  | cseq => exact .seq
  | cite_true hb => exact .ite_true hb
  | cite_false hb => exact .ite_false hb
  | cite_err hk => exact .ite_err hk
  | cwhile_true hb => exact .while_true hb
  | cwhile_false hb => exact .while_false hb
  | cwhile_err hk => exact .while_err hk
  | par => exact .par
  | atomic ho => rw [trRes_ofBigStep]; exact .atomic ho
  | await hb ho => rw [trRes_ofBigStep]; exact .await hb ho
  | await_err hk => exact .await_err hk
  | seqStep _ ih => rw [trRes_mapRt (g := (.seq · _)) fun _ => rfl]; exact .seqStep ih
  | seqDone => exact .seqDone
  | seqRet => exact .seqRet
  | frameStep _ ih => rw [trRes_mapRt (g := (.frame _ _ ·)) fun _ => rfl]; exact .frameStep ih
  | frameDone => rw [trRes_returnTo]; exact .frameDone
  | frameRet => rw [trRes_returnTo]; exact .frameRet
  | parLeft _ ih =>
      rw [trRes_inPar (place' := fun r ℓ => .par ℓ r _ _) fun _ _ => rfl]; exact .parLeft ih
  | parRight _ ih =>
      rw [trRes_inPar (place' := fun r ℓ => .par _ _ ℓ r) fun _ _ => rfl]; exact .parRight ih
  | parDone h₁ h₂ => exact .parDone (by rw [isDone_tr]; exact h₁) (by rw [isDone_tr]; exact h₂)

/-- Every new step of a translation is the translation of an old step. -/
theorem step_tr_inv : ∀ (r : Old.Rt) {σ res'}, CStep F (trRt r) σ res' →
    ∃ res, Old.CStep F r σ res ∧ trRes res = res'
  | .src (.cmd c), σ, res', h => by
      cases c with
      | skip => cases h
      | lassign x e =>
          cases h with
          | lassign_ok hv => exact ⟨_, .lassign_ok hv, rfl⟩
          | lassign_err hk => exact ⟨_, .lassign_err hk, rfl⟩
      | gassign gx e =>
          cases h with
          | gassign_ok hv => exact ⟨_, .gassign_ok hv, rfl⟩
          | gassign_err hk => exact ⟨_, .gassign_err hk, rfl⟩
      | store ga idx val =>
          cases h with
          | store_ok hi hv h0 hl => exact ⟨_, .store_ok hi hv h0 hl, rfl⟩
          | store_oob hi hv hn => exact ⟨_, .store_oob hi hv hn, rfl⟩
          | store_err_idx hk => exact ⟨_, .store_err_idx hk, rfl⟩
          | store_err_val hi hk => exact ⟨_, .store_err_val hi hk, rfl⟩
      | havocL x => cases h with | havocL v => exact ⟨_, .havocL v, rfl⟩
      | havocG gx => cases h with | havocG v => exact ⟨_, .havocG v, rfl⟩
      | assert b =>
          cases h with
          | assert_ok hb => exact ⟨_, .assert_ok hb, rfl⟩
          | assert_false hb => exact ⟨_, .assert_false hb, rfl⟩
          | assert_err hk => exact ⟨_, .assert_err hk, rfl⟩
      | assume b =>
          cases h with
          | assume_ok hb => exact ⟨_, .assume_ok hb, rfl⟩
          | assume_err hk => exact ⟨_, .assume_err hk, rfl⟩
      | ret => cases h with | ret => exact ⟨_, .ret, rfl⟩
      | retv e =>
          cases h with
          | retv_ok hv => exact ⟨_, .retv_ok hv, rfl⟩
          | retv_err hk => exact ⟨_, .retv_err hk, rfl⟩
      | call p args =>
          cases h with
          | call ha hp => exact ⟨_, .call ha hp, rfl⟩
          | call_err_args hk => exact ⟨_, .call_err_args hk, rfl⟩
          | call_undef ha hp => exact ⟨_, .call_undef ha hp, rfl⟩
      | lcall x p args =>
          cases h with
          | lcall ha hp => exact ⟨_, .lcall ha hp, rfl⟩
          | lcall_err_args hk => exact ⟨_, .lcall_err_args hk, rfl⟩
          | lcall_undef ha hp => exact ⟨_, .lcall_undef ha hp, rfl⟩
      | seq c₁ c₂ => cases h with | seq => exact ⟨_, .seq, rfl⟩
      | ite b c₁ c₂ =>
          cases h with
          | ite_true hb => exact ⟨_, .ite_true hb, rfl⟩
          | ite_false hb => exact ⟨_, .ite_false hb, rfl⟩
          | ite_err hk => exact ⟨_, .ite_err hk, rfl⟩
      | whileDo b c =>
          cases h with
          | while_true hb => exact ⟨_, .while_true hb, rfl⟩
          | while_false hb => exact ⟨_, .while_false hb, rfl⟩
          | while_err hk => exact ⟨_, .while_err hk, rfl⟩
  | .src (.seq c₁ c₂), σ, res', h => by cases h with | seq => exact ⟨_, .cseq, rfl⟩
  | .src (.ite b c₁ c₂), σ, res', h => by
      cases h with
      | ite_true hb => exact ⟨_, .cite_true hb, rfl⟩
      | ite_false hb => exact ⟨_, .cite_false hb, rfl⟩
      | ite_err hk => exact ⟨_, .cite_err hk, rfl⟩
  | .src (.whileDo b c), σ, res', h => by
      cases h with
      | while_true hb => exact ⟨_, .cwhile_true hb, rfl⟩
      | while_false hb => exact ⟨_, .cwhile_false hb, rfl⟩
      | while_err hk => exact ⟨_, .cwhile_err hk, rfl⟩
  | .src (.par c₁ c₂), σ, res', h => by cases h with | par => exact ⟨_, .par, rfl⟩
  | .src (.atomic c), σ, res', h => by
      cases h with | atomic ho => exact ⟨_, .atomic ho, trRes_ofBigStep _⟩
  | .src (.await b c), σ, res', h => by
      cases h with
      | await hb ho => exact ⟨_, .await hb ho, trRes_ofBigStep _⟩
      | await_err hk => exact ⟨_, .await_err hk, rfl⟩
  | .seq r c, σ, res', h => by
      rcases CStep.seq_inv h with ⟨res₀, h₀, rfl⟩ | ⟨hr, rfl⟩ | ⟨mv, hr, rfl⟩
      · obtain ⟨res, hs, rfl⟩ := step_tr_inv r h₀
        exact ⟨_, .seqStep hs, trRes_mapRt (fun _ => rfl) _⟩
      · rw [trRt_eq_skip] at hr; subst hr; exact ⟨_, .seqDone, rfl⟩
      · rw [trRt_eq_ret] at hr; subst hr; exact ⟨_, .seqRet, rfl⟩
  | .ret mv, σ, res', h => by cases h
  | .frame dst ℓ r, σ, res', h => by
      rcases CStep.frame_inv h with ⟨res₀, h₀, rfl⟩ | ⟨hr, rfl⟩ | ⟨mv, hr, rfl⟩
      · obtain ⟨res, hs, rfl⟩ := step_tr_inv r h₀
        exact ⟨_, .frameStep hs, trRes_mapRt (fun _ => rfl) _⟩
      · rw [trRt_eq_skip] at hr; subst hr; exact ⟨_, .frameDone, trRes_returnTo _ _ _ _⟩
      · rw [trRt_eq_ret] at hr; subst hr; exact ⟨_, .frameRet, trRes_returnTo _ _ _ _⟩
  | .par ℓ₁ r₁ ℓ₂ r₂, σ, res', h => by
      rcases CStep.par_inv h with ⟨res₁, h₁, rfl⟩ | ⟨res₂, h₂, rfl⟩ | ⟨hd₁, hd₂, rfl⟩
      · obtain ⟨res, hs, rfl⟩ := step_tr_inv r₁ h₁
        exact ⟨_, .parLeft hs, trRes_inPar (fun _ _ => rfl) _⟩
      · obtain ⟨res, hs, rfl⟩ := step_tr_inv r₂ h₂
        exact ⟨_, .parRight hs, trRes_inPar (fun _ _ => rfl) _⟩
      · rw [isDone_tr] at hd₁ hd₂
        exact ⟨_, .parDone hd₁ hd₂, rfl⟩

/-! ## Outcomes and `CHolds` -/

theorem reach_tr {r σ o} (h : Old.Reach F r σ o) : Reach F (trRt r) σ o := by
  induction h with
  | done hd => exact .done (by rw [isDone_tr]; exact hd)
  | step hs _ ih => exact .step (step_tr hs) ih
  | fault hf => exact .fault (step_tr hf)

theorem reach_tr_inv {r' σ o} (h : Reach F r' σ o) : ∀ r, trRt r = r' → Old.Reach F r σ o := by
  induction h with
  | done hd => intro r hr; subst hr; exact .done (by rw [← isDone_tr]; exact hd)
  | step hs _ ih =>
      intro r hr; subst hr
      obtain ⟨res, hs', he⟩ := step_tr_inv r hs
      cases res with
      | next r₀ σ₀ => cases he; exact .step hs' (ih r₀ rfl)
      | fault k => cases he
  | fault hf =>
      intro r hr; subst hr
      obtain ⟨res, hs', he⟩ := step_tr_inv r hf
      cases res with
      | next r₀ σ₀ => cases he
      | fault k => cases he; exact .fault hs'

/-- **The same outcomes.** -/
theorem reach_iff {r : Old.Rt} {σ o} : Old.Reach F r σ o ↔ Reach F (trRt r) σ o :=
  ⟨reach_tr, fun h => reach_tr_inv h r rfl⟩

theorem csafe_iff {r : Old.Rt} {σ} {Q : State → Prop} : Old.CSafe F r σ Q ↔ CSafe F (trRt r) σ Q :=
  ⟨fun h o ho => h o (reach_iff.2 ho), fun h o ho => h o (reach_iff.1 ho)⟩

/-- **`CHolds` of an old program is `CHolds` of its translation.** -/
theorem cholds_iff (s : CSpec) (P : Old.CProgram) : Old.CHolds s P ↔ CHolds s P.tr :=
  forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ => csafe_iff

/-! ## The rely-guarantee triple and `ProgramProvable` -/

section RG

open LHL.Conc.RG (Act GAssn Stable RGTable)

variable {Gh : Type} {Rl Gu : Act Gh} {Q : GAssn Gh} {R : Option Int → GAssn Gh}

theorem stepSafe_iff {S : Old.Rt → Gh → State → Prop} {S' : Rt → Gh → State → Prop}
    (hS : ∀ r g σ, S r g σ ↔ S' (trRt r) g σ) {g : Gh} {σ : State} (res : Old.StepRes) :
    Old.StepSafe Gu S g σ res ↔ RG.StepSafe Gu S' g σ (trRes res) := by
  cases res with
  | next r σ' => exact exists_congr fun g' => and_congr_right fun _ => hS r g' σ'
  | fault k => exact Iff.rfl

theorem safeN_iff : ∀ (n : Nat) (r : Old.Rt) (g : Gh) (σ : State),
    Old.SafeN F Rl Gu Q R n r g σ ↔ RG.SafeN F Rl Gu Q R n (trRt r) g σ
  | 0, _, _, _ => Iff.rfl
  | n + 1, r, g, σ => by
      have ih := safeN_iff n
      constructor
      · rintro ⟨hq, hr, hs, he⟩
        refine ⟨fun e => hq (trRt_eq_skip.1 e), fun mv e => hr mv (trRt_eq_ret.1 e),
          fun res' hc => ?_, fun hne g' γ' henv => ?_⟩
        · obtain ⟨res, hc', rfl⟩ := step_tr_inv r hc
          exact (stepSafe_iff ih res).1 (hs res hc')
        · exact (ih _ _ _).1 (he (fun e => hne (trRt_eq_skip.2 e)) g' γ' henv)
      · rintro ⟨hq, hr, hs, he⟩
        refine ⟨fun e => hq (trRt_eq_skip.2 e), fun mv e => hr mv (trRt_eq_ret.2 e),
          fun res hc => (stepSafe_iff ih res).2 (hs _ (step_tr hc)), fun hne g' γ' henv => ?_⟩
        exact (ih _ _ _).2 (he (fun e => hne (trRt_eq_skip.1 e)) g' γ' henv)

theorem validN_iff {Γ : RGTable Gh} {n : Nat} : Old.ValidN F Γ n ↔ RG.ValidN F Γ n :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => safeN_iff _ _ _ _

theorem triple_iff {Γ : RGTable Gh} {P : GAssn Gh} {C : Old.CCmd} :
    Old.Triple F Γ Rl Gu P C Q R ↔ RG.Triple F Γ Rl Gu P (tr C) Q R :=
  and_congr_right fun _ => forall_congr' fun _ => imp_congr validN_iff <|
    forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => safeN_iff _ _ _ _

theorem valid_iff {Γ : RGTable Gh} : Old.Valid F Γ ↔ RG.Valid F Γ :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => triple_iff

/-- **The conc-rg task predicate of an old program is that of its
    translation.** -/
theorem programProvable_iff (s : CSpec) (P : Old.CProgram) :
    Old.ProgramProvable s P ↔ RG.ProgramProvable s P.tr :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr valid_iff <| and_congr Iff.rfl <|
      forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ => triple_iff

end RG

/-! ## The benchmark programs (45f09abc98's `Bench/`, verbatim) -/

namespace Old.Bench

/-! The notation of 45f09abc98's `LHLConc/Notation.lean`, on the old
syntax (as much of it as the benchmarks use). -/

abbrev CMD (c : Cmd) : CCmd := .cmd c
abbrev CIF (b : BExpr) (c₁ c₂ : CCmd) : CCmd := .ite b c₁ c₂
abbrev CWHEN (b : BExpr) (c : CCmd) : CCmd := .ite b c (.cmd .skip)
abbrev CWHILE (b : BExpr) (c : CCmd) : CCmd := .whileDo b c
abbrev ATOMIC (c : Cmd) : CCmd := .atomic c

scoped infixr:18 " ;;; " => Old.CCmd.seq
scoped infixr:19 " ∥ " => Old.CCmd.par

namespace OnTheFlyGC

open LHL.Conc.Programs.OnTheFlyGC (M R white grey black reachCode shade shadePrev redirect
  chosenOk redirectIfOk choose append appendChecked mutInit locals arrays)

/-- §5: repeatedly, M2 = ⟨shade the previous target, and redirect⟩. -/
def mutatorCoarse : CCmd :=
  CMD mutInit ;;; CWHILE .tt (CMD choose ;;; ATOMIC (shadePrev ;; redirectIfOk))

/-- §6: repeatedly, M2.1 then M2.2. -/
def mutatorFine : CCmd :=
  CMD mutInit ;;; CWHILE .tt (ATOMIC shadePrev ;;; CMD choose ;;; ATOMIC redirectIfOk)

/-- "shade all roots", one root per step. -/
def shadeRoots : CCmd :=
  CMD ("i" ::= 0) ;;;
  CWHILE (V "i" <? R) (ATOMIC (shade (V "i")) ;;; CMD ("i" ::= V "i" + 1))

/-- The marking cycle, `C1` the action on a grey node `i`. -/
def markingCycle (C1 : CCmd) : CCmd :=
  CMD ("i" ::= 0 ;; "k" ::= M) ;;;
  CWHILE (0 <? V "k") (
    CMD ("c" ::= A "col" (V "i")) ;;;
    CIF (V "c" ==? .lit grey) (CMD ("k" ::= M) ;;; C1) (CMD ("k" ::= V "k" - 1)) ;;;
    CMD ("i" ::= (V "i" + 1) % M))

/-- §4's C1, one atomic step: shade both successors of `i`, make it black. -/
def C1Coarse : CCmd :=
  ATOMIC (shade (A "left" (V "i")) ;; shade (A "right" (V "i")) ;; "col"⟦V "i"⟧ ::= .lit black)

/-- §6's C1.1 … C1.5. -/
def C1Fine : CCmd :=
  CMD ("m1" ::= A "left" (V "i")) ;;;
  ATOMIC (shade (V "m1")) ;;;
  CMD ("m2" ::= A "right" (V "i")) ;;;
  ATOMIC (shade (V "m2")) ;;;
  CMD ("col"⟦V "i"⟧ ::= .lit black)

/-- The appending phase: append white nodes (checking they are garbage),
    whiten black ones, fail on a grey one. -/
def appending : CCmd :=
  CMD ("i" ::= 0) ;;;
  CWHILE (V "i" <? M) (
    CMD ("c" ::= A "col" (V "i")) ;;;
    CIF (V "c" ==? .lit white) (ATOMIC appendChecked)
      (CMD (IF (V "c" ==? .lit black) ("col"⟦V "i"⟧ ::= .lit white) FAIL)) ;;;
    CMD ("i" ::= V "i" + 1))

/-- The collector, forever: marking, then appending. -/
def collector (C1 : CCmd) : CCmd :=
  CWHILE .tt (shadeRoots ;;; markingCycle C1 ;;; appending)

def collectorCoarse : CCmd := collector C1Coarse
def collectorFine : CCmd := collector C1Fine

/-- A mutator beside a collector. -/
def program (mutator collector : CCmd) : CProgram where
  ints := ["M", "R"]
  arrays := arrays
  procs := []
  locals := locals
  main := mutator ∥ collector

def gcCoarse : CProgram := program mutatorCoarse collectorCoarse
def gcFine : CProgram := program mutatorFine collectorFine

end OnTheFlyGC

namespace ParallelQuickSort

open LHL.Conc.Programs.ParallelQuickSort (partition quicksort)

/-- The left thread: `quicksort(0, p - 1)`. -/
def left : CCmd := CMD (CALL "quicksort" [0, V "p" - 1])

/-- The right thread: `quicksort(p + 1, n - 1)`. -/
def right : CCmd := CMD (CALL "quicksort" [V "p" + 1, G "n" - 1])

/-- `if 0 < n - 1 then { p := partition(0, n - 1); left ∥ right }`. -/
def main : CCmd :=
  CWHEN (0 <? G "n" - 1) (CMD ("p" ::= CALL "partition" [0, G "n" - 1]) ;;; left ∥ right)

def program : CProgram where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("partition", partition), ("quicksort", quicksort)]
  locals := ["p"]
  main := main

end ParallelQuickSort

end Old.Bench

namespace Bench

/-- The translation of the old `gcCoarse` is the new one. -/
theorem gcCoarse_tr : Old.Bench.OnTheFlyGC.gcCoarse.tr = Programs.OnTheFlyGC.gcCoarse := rfl
theorem gcFine_tr : Old.Bench.OnTheFlyGC.gcFine.tr = Programs.OnTheFlyGC.gcFine := rfl
theorem parallelQuickSort_tr :
    Old.Bench.ParallelQuickSort.program.tr = Programs.ParallelQuickSort.program := rfl

/-- **The task statements mean what they meant**: on each benchmark,
    `CHolds` (conc-opsem) and `ProgramProvable` (conc-rg) of the old
    program and of the new one are equivalent. -/
theorem gcCoarse_cholds_iff :
    Old.CHolds Programs.OnTheFlyGC.spec Old.Bench.OnTheFlyGC.gcCoarse ↔
      CHolds Programs.OnTheFlyGC.spec Programs.OnTheFlyGC.gcCoarse := cholds_iff _ _
theorem gcFine_cholds_iff :
    Old.CHolds Programs.OnTheFlyGC.spec Old.Bench.OnTheFlyGC.gcFine ↔
      CHolds Programs.OnTheFlyGC.spec Programs.OnTheFlyGC.gcFine := cholds_iff _ _
theorem parallelQuickSort_cholds_iff :
    Old.CHolds Programs.ParallelQuickSort.spec Old.Bench.ParallelQuickSort.program ↔
      CHolds Programs.ParallelQuickSort.spec Programs.ParallelQuickSort.program := cholds_iff _ _

theorem gcCoarse_provable_iff :
    Old.ProgramProvable Programs.OnTheFlyGC.spec Old.Bench.OnTheFlyGC.gcCoarse ↔
      RG.ProgramProvable Programs.OnTheFlyGC.spec Programs.OnTheFlyGC.gcCoarse :=
  programProvable_iff _ _
theorem gcFine_provable_iff :
    Old.ProgramProvable Programs.OnTheFlyGC.spec Old.Bench.OnTheFlyGC.gcFine ↔
      RG.ProgramProvable Programs.OnTheFlyGC.spec Programs.OnTheFlyGC.gcFine :=
  programProvable_iff _ _
theorem parallelQuickSort_provable_iff :
    Old.ProgramProvable Programs.ParallelQuickSort.spec Old.Bench.ParallelQuickSort.program ↔
      RG.ProgramProvable Programs.ParallelQuickSort.spec Programs.ParallelQuickSort.program :=
  programProvable_iff _ _

end Bench

end LHL.Conc.Tests.Migration
