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
  Smoke test: two threads each increment a shared counter in one atomic
  step.  Every interleaving ends with the counter raised by two
  (`atomicInc_holds`), proved on the semantics by an invariant over
  configurations (`CSafe.of_invariant`).
-/
import LHLConc.Notation
import LHLConc.Lemmas
import LHLConc.WfCheck

namespace LHL.Conc.Examples.AtomicCounter

open LHL LHL.Conc

/-- `x := x + 1`, on the global `x`. -/
def inc : Cmd := G "x" ::= G "x" + 1

def main : CCmd := ATOMIC inc ∥ ATOMIC inc

def program : CProgram :=
  { ints := ["x"], arrays := [], procs := [], locals := [], main }

/-- The counter ends two above where it started. -/
def spec : CSpec := ⟨fun _ => True, fun σ₀ σ => σ.gv "x" = σ₀.gv "x" + 2⟩

theorem program_wf : WfCProgram program := by decide

/-! ## The proof -/

/-- A thread is before or after its increment. -/
def T (r : Rt) : Prop := r = .src (ATOMIC inc) ∨ r = .src (.basic .skip)

/-- How many increments a thread has done. -/
def doneN : Rt → Int
  | .src (.basic .skip) => 1
  | _ => 0

theorem thread_step {F : ProcTable} {a τ res} (ha : T a) (h : CStep F a τ res) :
    a = .src (ATOMIC inc) ∧
      res = .next (.src (.basic .skip)) (τ.updGVar "x" (τ.glob.vars "x" + 1)) := by
  rcases ha with rfl | rfl
  · refine ⟨rfl, ?_⟩
    cases h with
    | atomic hb =>
        cases hb with
        | gassign_ok hv =>
            simp only [evalExpr, IntBinOp.apply, Except.ok.injEq] at hv
            subst hv; rfl
        | gassign_err hk => simp [evalExpr, IntBinOp.apply] at hk
  · cases h

/-- Before the fork, during it (each thread before or after its
    increment, the counter raised by the number done), after the join. -/
def Inv (x₀ : Int) (r : Rt) (σ : State) : Prop :=
  (r = .src main ∧ σ.gv "x" = x₀) ∨
  (∃ ℓ₁ a ℓ₂ b, r = .par ℓ₁ a ℓ₂ b ∧ T a ∧ T b ∧ σ.gv "x" = x₀ + doneN a + doneN b) ∨
  (r = .src (.basic .skip) ∧ σ.gv "x" = x₀ + 2)

@[simp] theorem gv_updGVar (σ : State) (v : Int) :
    (σ.updGVar "x" v).glob.vars "x" = v := by
  simp [State.updGVar, upd]

theorem T_done {a} (ha : T a) (hd : a.isDone = true) : a = .src (.basic .skip) := by
  rcases ha with rfl | rfl
  · cases hd
  · rfl

theorem inv_step {F : ProcTable} {x₀ r σ r' σ'} (hi : Inv x₀ r σ)
    (h : CStep F r σ (.next r' σ')) : Inv x₀ r' σ' := by
  rcases hi with ⟨rfl, hx⟩ | ⟨ℓ₁, a, ℓ₂, b, rfl, ha, hb, hx⟩ | ⟨rfl, -⟩
  · cases h
    exact .inr (.inl ⟨_, _, _, _, rfl, .inl rfl, .inl rfl, by simp [doneN, hx]⟩)
  · rcases CStep.par_inv h with ⟨res₁, h₁, he⟩ | ⟨res₂, h₂, he⟩ | ⟨hd₁, hd₂, he⟩
    · obtain ⟨rfl, rfl⟩ := thread_step ha h₁
      cases he
      refine .inr (.inl ⟨_, _, _, _, rfl, .inr rfl, hb, ?_⟩)
      simp only [State.gv, doneN] at hx ⊢
      simp only [gv_updGVar]
      omega
    · obtain ⟨rfl, rfl⟩ := thread_step hb h₂
      cases he
      refine .inr (.inl ⟨_, _, _, _, rfl, ha, .inr rfl, ?_⟩)
      simp only [State.gv, doneN] at hx ⊢
      simp only [gv_updGVar]
      omega
    · cases he
      rw [T_done ha hd₁, T_done hb hd₂] at hx
      refine .inr (.inr ⟨rfl, ?_⟩)
      simp only [doneN, State.gv] at hx ⊢
      omega
  · cases h

theorem inv_fault {F : ProcTable} {x₀ r σ k} (hi : Inv x₀ r σ) : ¬ CStep F r σ (.fault k) := by
  intro h
  rcases hi with ⟨rfl, -⟩ | ⟨ℓ₁, a, ℓ₂, b, rfl, ha, hb, -⟩ | ⟨rfl, -⟩
  · cases h
  · rcases CStep.par_inv h with ⟨res₁, h₁, he⟩ | ⟨res₂, h₂, he⟩ | ⟨-, -, he⟩
    · obtain ⟨-, rfl⟩ := thread_step ha h₁; cases he
    · obtain ⟨-, rfl⟩ := thread_step hb h₂; cases he
    · cases he
  · cases h

theorem atomicInc_holds : CHolds spec program := by
  intro σ₀ _ _
  refine CSafe.of_invariant (Inv (σ₀.gv "x")) (.inl ⟨rfl, rfl⟩)
    (fun _ _ _ _ hi h => inv_step hi h) (fun _ _ _ hi => inv_fault hi) ?_
  intro r σ hi hd
  rcases hi with ⟨rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨-, hx⟩
  · cases hd
  · cases hd
  · exact hx

end LHL.Conc.Examples.AtomicCounter
