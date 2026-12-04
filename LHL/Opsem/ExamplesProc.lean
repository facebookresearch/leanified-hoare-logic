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
  Opsem reference proofs, a library function: `clamp` against its
  `Contract` (`ProcHolds`), and `main` of `clampProg` from that contract
  only (the body of `clamp` is never looked at).

  In scope: `LHL.Core` and `LHL.Notation` only (the program comes from
  `LHL.Examples.Programs`).  Helper lemmas are proved here.
-/
import LHL.Examples.Programs

namespace LHL.Opsem.Examples.Proc

open LHL LHL.Examples

attribute [local simp] evalExpr evalBExpr evalArgs IntCmpOp.apply State.updLocal State.updGVar
  upd calleeEntry assignParams Program.table tableOf findProc clampProc

/-- A `returning` contract only accepts exits with a value. -/
theorem retVal_of_returning {pre post i e} (h : (Contract.returning pre post).post i e) :
    ∃ v, e.retVal = some v := by
  rcases e with _ | ⟨_ | v, _⟩
  · exact h.elim
  · exact h.elim
  · exact ⟨v, rfl⟩

theorem clamp_holds : ProcHolds clampSpec clampProg.table "clamp" := by
  refine ⟨clampProc, rfl, ?_⟩
  rintro ⟨γ, vs⟩ - ⟨x, lo, hi, rfl, hle⟩ o h
  cases h with
  | ite_err hb => simp at hb
  | ite_true hb h =>
    simp at hb
    cases h with
    | retv_err hv => simp at hv
    | retv_ok hv =>
      simp at hv; subst hv
      exact ⟨_, rfl, ⟨_, _, _, rfl, by omega, by omega, by omega, rfl⟩⟩
  | ite_false hb h =>
    simp at hb
    cases h with
    | ite_err hb' => simp at hb'
    | ite_true hb' h =>
      simp at hb'
      cases h with
      | retv_err hv => simp at hv
      | retv_ok hv =>
        simp at hv; subst hv
        exact ⟨_, rfl, ⟨_, _, _, rfl, by omega, by omega, by omega, rfl⟩⟩
    | ite_false hb' h =>
      simp at hb'
      cases h with
      | retv_err hv => simp at hv
      | retv_ok hv =>
        simp at hv; subst hv
        exact ⟨_, rfl, ⟨_, _, _, rfl, by omega, by omega, by omega, rfl⟩⟩

/-- `main`, through `clamp`'s contract only. -/
theorem clampMain_holds (hclamp : ProcHolds clampSpec clampProg.table "clamp") :
    Holds clampMainSpec clampProg := by
  obtain ⟨proc, hproc, hsafe⟩ := hclamp
  have hlen : proc.params.length = 3 := by simp [clampProg] at hproc; subst hproc; rfl
  refine ⟨_, rfl, fun σ₀ _ _ o ho => ?_⟩
  have hcall := hsafe (σ₀.glob, [σ₀.glob.vars "g", 0, 255]) (by simp [hlen])
    ⟨_, _, _, rfl, by omega⟩
  cases ho with
  | seq_ret h => cases h
  | seq_err h =>
    cases h with
    | lcall_err_args ha => simp at ha
    | lcall_undef _ hp => simp [clampProg] at hp
    | lcall_err_body ha hp hb =>
      simp at ha; subst ha; rw [hproc] at hp; cases hp
      obtain ⟨_, he, _⟩ := hcall _ hb
      cases he
    | lcall_noval ha hp hb hnone =>
      simp at ha; subst ha; rw [hproc] at hp; cases hp
      obtain ⟨_, he, hpost⟩ := hcall _ hb
      cases he
      obtain ⟨v, hv⟩ := retVal_of_returning hpost
      rw [hnone] at hv; cases hv
  | seq_ok h₁ h₂ =>
    cases h₁ with
    | lcall_ok ha hp hb =>
      simp at ha; subst ha; rw [hproc] at hp; cases hp
      obtain ⟨_, he, hpost⟩ := hcall _ hb
      cases he
      obtain ⟨_, _, _, hargs, hlo, hhi, -, -⟩ := hpost
      simp at hargs; obtain ⟨-, rfl, rfl⟩ := hargs
      cases h₂ with
      | gassign_err h => simp at h
      | gassign_ok h =>
        simp at h; subst h
        exact ⟨_, rfl, by simp [clampMainSpec, Exit.state, State.gv]; omega⟩

theorem clampProg_holds : Holds clampMainSpec clampProg :=
  clampMain_holds clamp_holds

end LHL.Opsem.Examples.Proc
