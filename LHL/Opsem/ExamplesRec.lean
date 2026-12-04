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
  Opsem reference proofs, recursion: `fact` against its `Contract`
  (`ProcHolds`, by induction on the argument; the recursive call is
  inverted and the induction hypothesis applied to its body's run), and
  `main` of `factProg` through that contract only.

  In scope: `LHL.Core` and `LHL.Notation` only (the program comes from
  `LHL.Examples.Programs`).  Helper lemmas are proved here.
-/
import LHL.Examples.Programs

namespace LHL.Opsem.Examples.Rec

open LHL LHL.Examples

attribute [local simp] evalExpr evalBExpr evalArgs IntCmpOp.apply IntBinOp.apply
  State.updLocal State.updGVar upd calleeEntry assignParams Program.table tableOf findProc factProc

/-- A `returning` contract only accepts exits with a value. -/
theorem retVal_of_returning {pre post i e} (h : (Contract.returning pre post).post i e) :
    ∃ v, e.retVal = some v := by
  rcases e with _ | ⟨_ | v, _⟩
  · exact h.elim
  · exact h.elim
  · exact ⟨v, rfl⟩

/-- `fact` from a call with a natural argument `m`: no fault, and every
    exit returns `m!` with the globals unchanged. -/
theorem fact_body (m : Nat) (γ : GlobalState) :
    Safe factProg.table factProc.body (calleeEntry γ factProc [(m : Int)])
      (factSpec.post (γ, [(m : Int)])) := by
  induction m generalizing γ with
  | zero =>
    intro o h
    cases h with
    | ite_err hb => simp at hb
    | ite_false hb _ => simp at hb
    | ite_true _ h =>
      cases h with
      | retv_ok hv =>
        simp at hv; subst hv
        exact ⟨_, rfl, ⟨0, rfl, by simp [factorial], rfl⟩⟩
      | retv_err hv => simp at hv
  | succ m ih =>
    intro o h
    cases h with
    | ite_err hb => simp at hb
    | ite_true hb _ => simp at hb; omega
    | ite_false _ h =>
      cases h with
      | seq_ret h => cases h
      | seq_err h =>
        cases h with
        | lcall_err_args ha => simp at ha
        | lcall_undef _ hp => simp [factProg] at hp
        | lcall_err_body ha hp hb =>
          simp [factProg] at ha hp; subst ha hp
          obtain ⟨_, he, _⟩ := ih _ _ hb
          cases he
        | lcall_noval ha hp hb hnone =>
          simp [factProg] at ha hp; subst ha hp
          obtain ⟨_, he, hpost⟩ := ih _ _ hb
          cases he
          obtain ⟨v, hv⟩ := retVal_of_returning hpost
          rw [hnone] at hv; cases hv
      | seq_ok h₁ h₂ =>
        cases h₁ with
        | lcall_ok ha hp hb =>
          simp [factProg] at ha hp; subst ha hp
          obtain ⟨_, he, hpost⟩ := ih _ _ hb
          cases he
          obtain ⟨n', hargs, hv, hglob⟩ := hpost
          simp at hargs; subst hargs
          cases h₂ with
          | retv_err hv => simp at hv
          | retv_ok hv' =>
            simp at hv'; subst hv'
            refine ⟨_, rfl, ⟨_, rfl, ?_, hglob⟩⟩
            simp [hv, factorial]

theorem fact_holds : ProcHolds factSpec factProg.table "fact" := by
  refine ⟨factProc, rfl, ?_⟩
  rintro ⟨γ, vs⟩ - ⟨n, rfl, hn⟩
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
  exact fact_body m γ

/-- `main`, through `fact`'s contract only. -/
theorem factMain_holds : Holds factMainSpec factProg := by
  obtain ⟨proc, hproc, hfact⟩ := fact_holds
  refine ⟨_, rfl, fun σ₀ _ hpre o ho => ?_⟩
  simp only [factMainSpec, State.gv] at hpre
  -- the call's entry is admitted by the contract
  have hcall : ∀ e, BigStep factProg.table proc.body
      (calleeEntry σ₀.glob proc [σ₀.glob.vars "k"]) e →
      ∃ x, e = .ok x ∧ factSpec.post (σ₀.glob, [σ₀.glob.vars "k"]) x :=
    hfact (_, _) (by simp [factProg] at hproc; subst hproc; rfl) ⟨_, rfl, hpre⟩
  cases ho with
  | seq_ret h => cases h
  | seq_err h =>
    cases h with
    | lcall_err_args ha => simp at ha
    | lcall_undef _ hp => simp [factProg] at hp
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
      obtain ⟨n, hargs, hv, -⟩ := hpost
      simp at hargs; subst hargs
      cases h₂ with
      | gassign_err h => simp at h
      | gassign_ok h =>
        simp at h; subst h
        exact ⟨_, rfl, by simp [factMainSpec, Exit.state, State.gv, hv]⟩

end LHL.Opsem.Examples.Rec
