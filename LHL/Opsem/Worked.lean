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
  A worked example of the opsem method: a program with a conditional,
  proved from the definitions of `LHL.Core` alone.

  It imports only the opsem scope, as a task does.  The proof inverts
  `BigStep` with `cases` and writes every helper lemma itself: there is no
  lemma library about the semantics.  The program is not a benchmark task.
-/
import LHL.Opsem.Scope

namespace LHL.Opsem.Worked

open LHL LHL.Interp

/-- `m` gets the larger of `a` and `b`, plus one. -/
def body : Cmd :=
  IF (G "a" <? G "b") ("m" ::= G "b") ("m" ::= G "a") ;;
  "m" ::= V "m" + 1

def program : Program where
  ints := ["a", "b"]
  arrays := []
  procs := [("main", proc [] ["m"] body)]
  main := "main"

/-- `m` ends above both `a` and `b`. -/
def spec : Spec where
  pre := fun _ => True
  post := fun σ₀ e => σ₀.gv "a" < e.state.lv "m" ∧ σ₀.gv "b" < e.state.lv "m"

attribute [local simp] evalExpr evalBExpr IntCmpOp.apply IntBinOp.apply State.updLocal upd

/-- The conditional, inverted once: it cannot fault, falls through with
    the globals unchanged, and leaves `m` at least `a` and `b`. -/
theorem branch {σ : State} {o : Except Fault Exit}
    (h : BigStep program.table (IF (G "a" <? G "b") ("m" ::= G "b") ("m" ::= G "a")) σ o) :
    ∃ σ', o = .ok (.ok σ') ∧ σ'.glob = σ.glob ∧
      σ.glob.vars "a" ≤ σ'.loc "m" ∧ σ.glob.vars "b" ≤ σ'.loc "m" := by
  cases h with
  | ite_err hb => simp at hb
  | ite_true hb hc =>
    cases hc with
    | lassign_err hv => simp at hv
    | lassign_ok hv =>
      simp at hb hv; subst hv
      exact ⟨_, rfl, rfl, by simp; omega, by simp⟩
  | ite_false hb hc =>
    cases hc with
    | lassign_err hv => simp at hv
    | lassign_ok hv =>
      simp at hb hv; subst hv
      exact ⟨_, rfl, rfl, by simp, by simp; omega⟩

theorem program_holds : Holds spec program := by
  refine ⟨_, rfl, fun σ₀ hentry _ o ho => ?_⟩
  obtain ⟨gv, contents, rfl, -⟩ := hentry
  -- `c₁ ;; c₂`: the first command faults, returns, or falls through
  cases ho with
  | seq_err h => obtain ⟨_, he, -⟩ := branch h; cases he
  | seq_ret h => obtain ⟨_, he, -⟩ := branch h; cases he
  | seq_ok h₁ h₂ =>
    obtain ⟨σ', he, hg, ha, hb⟩ := branch h₁
    cases he
    cases h₂ with
    | lassign_err hv => simp at hv
    | lassign_ok hv =>
      simp at hv; subst hv
      simp [spec, State.gv, State.lv, Exit.state] at ha hb ⊢
      omega

end LHL.Opsem.Worked
