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
  Opsem reference proofs, straight-line code: `svSafe` (`havoc`,
  `assume`, `assert`), `counterProg` (globals, two void calls inlined,
  `main` returning a value) and `vacuousProg` (`assume false`).

  In scope: `LHL.Core` and `LHL.Notation` only (the programs come from
  `LHL.Examples.Programs`, which imports nothing else; checked by
  `LHL/Tests/OpsemScope.lean`).  Every step inverts `BigStep` with
  `cases`; the only helper lemma (`incr_run`) is proved here.
-/
import LHL.Examples.Programs

namespace LHL.Opsem.Examples.Straight

open LHL LHL.Examples

attribute [local simp] evalExpr evalBExpr evalArgs IntCmpOp.apply IntBinOp.apply
  State.updLocal State.updGVar upd calleeEntry assignParams Program.table tableOf findProc

/-! ## SV-COMP style: `havoc`, `assume`, `assert` -/

theorem svSafe_holds : Holds safetySpec svSafe := by
  refine ⟨_, rfl, fun σ₀ _ _ o ho => ?_⟩
  -- `HAVOC "x" ;; rest`: the havoc always falls through, with any `x`
  cases ho with
  | seq_err h => cases h
  | seq_ret h => cases h
  | seq_ok h₁ h₂ =>
  cases h₁ with
  | havocL x =>
  -- `ASSUME (0 ≤ x ∧ x < 100) ;; rest`: the guard evaluates, and is true
  cases h₂ with
  | seq_err h => cases h with
    | assume_err h => by_cases hx : 0 ≤ x <;> simp [hx] at h
  | seq_ret h => cases h
  | seq_ok h₁ h₂ =>
  cases h₁ with
  | assume_ok hb =>
  -- `"y" ::= x * 2 ;; ASSERT (y < 200)`
  cases h₂ with
  | seq_err h => cases h with
    | lassign_err h => simp at h
  | seq_ret h => cases h
  | seq_ok h₁ h₂ =>
  cases h₁ with
  | lassign_ok hv =>
  simp at hv hb
  cases h₂ with
  | assert_ok _ => exact ⟨_, rfl, trivial⟩
  | assert_false h => by_cases hx : 0 ≤ x <;> simp [hx] at hb h hv <;> omega
  | assert_err h => simp at h

/-! ## Globals and void calls -/

/-- Every run of `CALL "incr" []` adds one to `g` (the callee's body is
    inverted inside the call). -/
theorem incr_run {σ : State} {o : Except Fault Exit}
    (h : BigStep counterProg.table (CALL "incr" []) σ o) :
    o = .ok (.ok (σ.updGVar "g" (σ.glob.vars "g" + 1))) := by
  cases h with
  | call_err_args h => simp at h
  | call_undef _ hp => simp [counterProg] at hp
  | call_err_body _ hp hb =>
    simp [counterProg] at hp; subst hp
    cases hb with | gassign_err h => simp at h
  | call_ok ha hp hb =>
    simp [counterProg] at hp ha; subst hp ha
    cases hb with
    | gassign_ok hv => simp [incr] at hv; subst hv; rfl

theorem counter_holds : Holds counterSpec counterProg := by
  refine ⟨_, rfl, fun σ₀ _ _ o ho => ?_⟩
  cases ho with
  | seq_err h => cases h
  | seq_ret h => cases h
  | seq_ok h₁ h₂ =>
  cases h₁ with
  | havocG h =>
  cases h₂ with
  | seq_err h => cases h with | gassign_err h => simp at h
  | seq_ret h => cases h
  | seq_ok h₁ h₂ =>
  cases h₁ with
  | gassign_ok hv =>
  -- the two calls: `incr_run` says where each one ends
  cases h₂ with
  | seq_err h => cases incr_run h
  | seq_ret h => cases incr_run h
  | seq_ok h₁ h₂ =>
  cases incr_run h₁
  cases h₂ with
  | seq_err h => cases incr_run h
  | seq_ret h => cases incr_run h
  | seq_ok h₁ h₂ =>
  cases incr_run h₁
  cases h₂ with
  | retv_err h => simp at h
  | retv_ok h =>
    simp at hv h; subst hv h
    exact ⟨_, rfl, by simp [counterSpec, Exit.retVal, Exit.state, State.gv]⟩

/-! ## `assume false` -/

theorem vacuous_holds (s : Spec) : Holds s vacuousProg := by
  refine ⟨_, rfl, fun σ₀ _ _ o ho => ?_⟩
  cases ho with
  | seq_err h => cases h with | assume_err h => simp at h
  | seq_ret h => cases h
  | seq_ok h _ => cases h with | assume_ok h => simp at h

end LHL.Opsem.Examples.Straight
