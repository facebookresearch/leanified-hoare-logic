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
  The Hoare method (untrusted; measured against `LHL/Core.lean` by
  `LHL/Hoare/HoareSoundAndComplete.lean`).  This file is what a reader
  needs to know what a Hoare proof is:

  * `HoareP F Γ P c Q`, with `P : Assn` and `Q : Exit → Prop`: from any
    state satisfying `P`, `c` cannot fault and every exit it reaches
    (falling through, or returning with an optional value) satisfies `Q`.
    The rules are syntax-directed, one per command.  Leaf premises state
    the evaluation facts (no fault, the value) and the postcondition of
    the updated state; bit-vector operations need nothing special.  There
    is no consequence constructor: consequence is admissible
    (`LHL/Hoare/HoareHelpers.lean`).
  * Calls go through a contract table `Γ : Contracts` (one `Contract` per
    name, `LHL/Logic/Tables.lean`): a call of `p` from the initial state
    `(γ, vs)` (the caller's globals, the argument values) must establish
    `(Γ p).pre (γ, vs)`, and may assume `(Γ p).post (γ, vs)` of the
    callee's exit.  The table is checked once, by `Valid`: every body is
    derivable from its exact entry state under its entry condition
    (recursion is allowed).  The two faults of calls appear as premises:
    the callee must exist (`F p = some proc`, else `undefinedProcedure`),
    and the callee of `x := p(…)` must return a value (else
    `noReturnValue`).
  * `ProgramProvable s prog`, the statement of a task: some
    valid contract table under which `main`'s body is derivable from each
    entry state the precondition admits.  It mentions no execution; that
    it is equivalent to `Holds s prog` is
    `LHL.Hoare.programProvable_iff_holds` (`HoareSoundAndComplete.lean`).
-/

import LHL.Logic.Tables
import Lean.Meta.Tactic.Simp.RegisterCommand

/-- The Hoare method's simp set, filled by `LHL/Hoare/HoareHelpers.lean` and
    used by its tactic `hoare_simp` (not part of Lean's default simp set). -/
register_simp_attr hoare_simp_set

namespace LHL.Hoare

open LHL

/-- What `c₁` must ensure in `c₁ ; c₂`: a fall-through reaches the
    intermediate assertion `R`, a return satisfies `Q` at once. -/
def SeqPost (R : Assn) (Q : Exit → Prop) : Exit → Prop
  | .ok σ => R σ
  | .ret mv σ => Q (.ret mv σ)

/-- What a loop body must ensure: a fall-through restores the invariant
    `I`, a return satisfies `Q` at once. -/
abbrev LoopPost (I : Assn) (Q : Exit → Prop) : Exit → Prop := SeqPost I Q

/-- The state after a call returns: the callee's final globals, the
    caller's locals. -/
def afterCall (σ : State) (e : Exit) : State :=
  { glob := e.state.glob, loc := σ.loc }

/-- The state after `x := p(…)` returns `v`: the callee's final globals,
    the caller's locals with `x` set to `v`. -/
def afterLCall (σ : State) (x : Var) (v : Int) (e : Exit) : State :=
  { glob := e.state.glob, loc := upd σ.loc x v }

/-! ## The rules -/

/-- The Hoare rules, one per command. -/
inductive HoareP (F : ProcTable) (Γ : Contracts) :
    Assn → Cmd → (Exit → Prop) → Prop where
  | skip {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → Q (.ok σ)) →
      HoareP F Γ P .skip Q
  | lassign {x : Var} {e : Expr} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∃ v, evalExpr e σ = .ok v ∧ Q (.ok (σ.updLocal x v))) →
      HoareP F Γ P (.lassign x e) Q
  | gassign {gx : GVar} {e : Expr} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∃ v, evalExpr e σ = .ok v ∧ Q (.ok (σ.updGVar gx v))) →
      HoareP F Γ P (.gassign gx e) Q
  | store {ga : GAVar} {idx val : Expr} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∃ i v, evalExpr idx σ = .ok i ∧ evalExpr val σ = .ok v ∧
        0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length ∧
        Q (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)))) →
      HoareP F Γ P (.store ga idx val) Q
  | havocL {x : Var} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∀ v, Q (.ok (σ.updLocal x v))) →
      HoareP F Γ P (.havocL x) Q
  | havocG {gx : GVar} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∀ v, Q (.ok (σ.updGVar gx v))) →
      HoareP F Γ P (.havocG gx) Q
  | assert {b : BExpr} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → evalBExpr b σ = .ok true ∧ Q (.ok σ)) →
      HoareP F Γ P (.assert b) Q
  | assume {b : BExpr} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → Q (.ok σ))) →
      HoareP F Γ P (.assume b) Q
  | ret {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → Q (.ret none σ)) →
      HoareP F Γ P .ret Q
  | retv {e : Expr} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∃ v, evalExpr e σ = .ok v ∧ Q (.ret (some v) σ)) →
      HoareP F Γ P (.retv e) Q
  | call {p : PName} {args : List Expr} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
        (Γ p).pre (σ.glob, vs) ∧
        ∀ e, (Γ p).post (σ.glob, vs) e → Q (.ok (afterCall σ e))) →
      HoareP F Γ P (.call p args) Q
  | lcall {x : Var} {p : PName} {args : List Expr} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
        (Γ p).pre (σ.glob, vs) ∧
        ∀ e, (Γ p).post (σ.glob, vs) e →
          ∃ v, e.retVal = some v ∧ Q (.ok (afterLCall σ x v e))) →
      HoareP F Γ P (.lcall x p args) Q
  | seq {c₁ c₂ : Cmd} {P R : Assn} {Q : Exit → Prop} :
      HoareP F Γ P c₁ (SeqPost R Q) →
      HoareP F Γ R c₂ Q →
      HoareP F Γ P (.seq c₁ c₂) Q
  | ite {b : BExpr} {c₁ c₂ : Cmd} {P : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → ∃ bv, evalBExpr b σ = .ok bv) →
      HoareP F Γ (fun σ => P σ ∧ evalBExpr b σ = .ok true) c₁ Q →
      HoareP F Γ (fun σ => P σ ∧ evalBExpr b σ = .ok false) c₂ Q →
      HoareP F Γ P (.ite b c₁ c₂) Q
  | whileDo {b : BExpr} {c : Cmd} {P I : Assn} {Q : Exit → Prop} :
      (∀ σ, P σ → I σ) →
      (∀ σ, I σ → ∃ bv, evalBExpr b σ = .ok bv) →
      HoareP F Γ (fun σ => I σ ∧ evalBExpr b σ = .ok true) c (LoopPost I Q) →
      (∀ σ, I σ → evalBExpr b σ = .ok false → Q (.ok σ)) →
      HoareP F Γ P (.whileDo b c) Q

/-- The contract table is discharged once for all procedures: every body
    is derivable, under `Γ` itself, from its exact entry state under its
    entry condition, toward its exit postcondition. -/
def Valid (F : ProcTable) (Γ : Contracts) : Prop :=
  ∀ (p : PName) (proc : Proc) (i : InitialState),
    F p = some proc → (Γ p).pre i →
    HoareP F Γ (fun σ => σ = calleeEntry i.1 proc i.2) proc.body ((Γ p).post i)

/-! ## The statement of a task -/

/-- A Hoare proof of `prog` against `s`: a contract table `Γ`, valid for
    the program's procedures (every body derivable under `Γ` itself), and
    `main`'s body derivable under `Γ` from each entry state `σ₀` the
    precondition admits, toward `s.post σ₀`.  The table is the proof's
    choice; tables built from a list of `Contract`s are
    `specContracts prog.table specs` (`LHL/Logic/Tables.lean`), validated
    by `specContracts_valid` (`LHL/Hoare/HoareHelpers.lean`). -/
def ProgramProvable (s : Spec) (prog : Program) : Prop :=
  ∃ Γ : Contracts, Valid prog.table Γ ∧
    ∃ proc, findProc prog.procs prog.main = some proc ∧
      ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
        HoareP prog.table Γ (fun σ => σ = σ₀) proc.body (s.post σ₀)

/-! ## Per-procedure statements

A whole-program proof from a fixed contract table (`specContracts`)
splits into one obligation per procedure and one for `main`
(`programProvable_of_specs`, `LHL/Hoare/HoareHelpers.lean`).  The clib
per-procedure tasks state these obligations one at a time. -/

/-- The body of `p` derives the contract `s` under `Γ`, from the entry
    state of every call `ProcHolds` quantifies over: the share of `Valid`
    that one procedure contributes. -/
def ProcHoare (Γ : Contracts) (s : Contract) (F : ProcTable) (p : PName) : Prop :=
  ∃ proc, F p = some proc ∧
    ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
      HoareP F Γ (fun σ => σ = calleeEntry i.1 proc i.2) proc.body (s.post i)

/-- `main`'s body derives `s` under `Γ` from every entry state `s` admits:
    the second half of `ProgramProvable`, for a given table. -/
def MainHoare (Γ : Contracts) (s : Spec) (prog : Program) : Prop :=
  ∃ proc, findProc prog.procs prog.main = some proc ∧
    ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
      HoareP prog.table Γ (fun σ => σ = σ₀) proc.body (s.post σ₀)

end LHL.Hoare
