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
  Smoke test: two threads each increment a shared counter `x` by a read
  and a write (two steps), inside a critical section guarded by the
  lock `m` (`LOCK`, an `await`).  Every interleaving ends with `x`
  raised by two (`lockedInc_holds`), proved on the semantics by an
  invariant over configurations: each thread at one of its eleven
  control points (`P`), `m` the number of threads in the critical
  section, at most one, and a thread that has read `x` and not yet
  written it holding the current value of `x` in `t`.
  `RacyCounter.lean` drops the lock and loses an update.
-/
import LHLConc.Notation
import LHLConc.Lemmas
import LHLConc.WfCheck

namespace LHL.Conc.Examples.LockedCounter

open LHL LHL.Conc

/-- `t := x`. -/
def read : Cmd := "t" ::= G "x"
/-- `x := t + 1`. -/
def write : Cmd := G "x" ::= V "t" + 1
/-- The critical section, then the release. -/
def rest : CCmd := CMD (read ;; write) ;;; UNLOCK "m"
/-- `lock m; t := x; x := t + 1; unlock m`. -/
def thread : CCmd := LOCK "m" ;;; rest

def main : CCmd := thread ∥ thread

def program : CProgram :=
  { ints := ["x", "m"], arrays := [], procs := [], locals := ["t"], main }

/-- From a free lock, the counter ends two above where it started. -/
def spec : CSpec := ⟨fun σ => σ.gv "m" = 0, fun σ₀ σ => σ.gv "x" = σ₀.gv "x" + 2⟩

theorem program_wf : WfCProgram program := by decide

/-! ## The proof -/

/-- A thread's control points, in order. -/
def P : Nat → Rt
  | 0 => .src thread
  | 1 => .seq (.src (LOCK "m")) rest
  | 2 => .seq (.src (.basic .skip)) rest
  | 3 => .src rest
  | 4 => .seq (.src (CMD (read ;; write))) (UNLOCK "m")
  | 5 => .seq (.seq (.src (CMD read)) (CMD write)) (UNLOCK "m")
  | 6 => .seq (.seq (.src (.basic .skip)) (CMD write)) (UNLOCK "m")
  | 7 => .seq (.src (CMD write)) (UNLOCK "m")
  | 8 => .seq (.src (.basic .skip)) (UNLOCK "m")
  | 9 => .src (UNLOCK "m")
  | _ => .src (.basic .skip)

/-- What the step from each control point does to the view. -/
def eff : Nat → State → State
  | 1, τ => τ.updGVar "m" 1
  | 5, τ => τ.updLocal "t" (τ.glob.vars "x")
  | 7, τ => τ.updGVar "x" (τ.loc "t" + 1)
  | 9, τ => τ.updGVar "m" 0
  | _, τ => τ

/-- From control point `k < 10` the only step goes to `k + 1`, doing
    `eff k`; the lock is taken only when free; nothing faults. -/
theorem thread_step {F : ProcTable} : ∀ k {τ res}, CStep F (P k) τ res →
    k < 10 ∧ (k = 1 → τ.glob.vars "m" = 0) ∧ res = .next (P (k + 1)) (eff k τ)
  | 0, τ, res, h => by cases h; exact ⟨by decide, nofun, rfl⟩
  | 1, τ, res, h => by
      cases h with
      | seqStep h =>
          cases h with
          | await hb ho =>
              cases ho with
              | gassign_ok hv =>
                  simp [evalExpr] at hv
                  simp [evalBExpr, evalExpr, IntCmpOp.apply] at hb
                  subst hv
                  exact ⟨by decide, fun _ => hb, rfl⟩
              | gassign_err hk => simp [evalExpr] at hk
          | await_err hk => simp [evalBExpr, evalExpr] at hk
  | 2, τ, res, h => by
      cases h with
      | seqStep h => cases h
      | seqDone => exact ⟨by decide, nofun, rfl⟩
  | 3, τ, res, h => by cases h; exact ⟨by decide, nofun, rfl⟩
  | 4, τ, res, h => by
      cases h with
      | seqStep h => cases h; exact ⟨by decide, nofun, rfl⟩
  | 5, τ, res, h => by
      cases h with
      | seqStep h =>
          cases h with
          | seqStep h =>
              cases h with
              | lassign_ok hv => simp [evalExpr] at hv; subst hv; exact ⟨by decide, nofun, rfl⟩
              | lassign_err hk => simp [evalExpr] at hk
  | 6, τ, res, h => by
      cases h with
      | seqStep h =>
          cases h with
          | seqStep h => cases h
          | seqDone => exact ⟨by decide, nofun, rfl⟩
  | 7, τ, res, h => by
      cases h with
      | seqStep h =>
          cases h with
          | gassign_ok hv => simp [evalExpr, IntBinOp.apply] at hv; subst hv; exact ⟨by decide, nofun, rfl⟩
          | gassign_err hk => simp [evalExpr, IntBinOp.apply] at hk
  | 8, τ, res, h => by
      cases h with
      | seqStep h => cases h
      | seqDone => exact ⟨by decide, nofun, rfl⟩
  | 9, τ, res, h => by
      cases h with
      | gassign_ok hv => simp [evalExpr] at hv; subst hv; exact ⟨by decide, nofun, rfl⟩
      | gassign_err hk => simp [evalExpr] at hk
  | k + 10, τ, res, h => by cases h

/-- Whether a thread at `k` holds the lock. -/
def held (k : Nat) : Int := if 2 ≤ k ∧ k ≤ 9 then 1 else 0
/-- Whether a thread at `k` has written `x`. -/
def wrote (k : Nat) : Int := if 8 ≤ k then 1 else 0
/-- A thread at `k` that has read `x` and not yet written it holds the
    current value of `x` in `t`. -/
def Th (g : GlobalState) (ℓ : Var → Int) (k : Nat) : Prop :=
  k ≤ 10 ∧ ((k = 6 ∨ k = 7) → ℓ "t" = g.vars "x")

/-- A step of one thread keeps the facts of both, and the counts. -/
theorem pair_step {x₀ : Int} {g : GlobalState} {ℓ₁ ℓ₂ : Var → Int} {k₁ k₂ : Nat}
    (h₁ : Th g ℓ₁ k₁) (h₂ : Th g ℓ₂ k₂) (hs : held k₁ + held k₂ ≤ 1)
    (hm : g.vars "m" = held k₁ + held k₂) (hx : g.vars "x" = x₀ + wrote k₁ + wrote k₂)
    (hk : k₁ < 10) (hg : k₁ = 1 → g.vars "m" = 0) :
    Th (eff k₁ ⟨g, ℓ₁⟩).glob (eff k₁ ⟨g, ℓ₁⟩).loc (k₁ + 1) ∧ Th (eff k₁ ⟨g, ℓ₁⟩).glob ℓ₂ k₂ ∧
      held (k₁ + 1) + held k₂ ≤ 1 ∧
      (eff k₁ ⟨g, ℓ₁⟩).glob.vars "m" = held (k₁ + 1) + held k₂ ∧
      (eff k₁ ⟨g, ℓ₁⟩).glob.vars "x" = x₀ + wrote (k₁ + 1) + wrote k₂ := by
  obtain ⟨hk₂, ht₂⟩ := h₂
  obtain ⟨-, ht₁⟩ := h₁
  have hH : (2 ≤ k₂ ∧ k₂ ≤ 9 ∧ held k₂ = 1) ∨ ((k₂ < 2 ∨ 9 < k₂) ∧ held k₂ = 0) := by
    unfold held; split <;> omega
  have hW : (8 ≤ k₂ ∧ wrote k₂ = 1) ∨ (k₂ < 8 ∧ wrote k₂ = 0) := by
    unfold wrote; split <;> omega
  generalize held k₂ = H₂ at *
  generalize wrote k₂ = W₂ at *
  have : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 ∨ k₁ = 3 ∨ k₁ = 4 ∨ k₁ = 5 ∨ k₁ = 6 ∨ k₁ = 7 ∨ k₁ = 8 ∨
      k₁ = 9 := by omega
  rcases hH with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rcases hW with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨⟨?_, ?_⟩, ⟨hk₂, ?_⟩, ?_, ?_, ?_⟩ <;>
  simp (config := { decide := true }) only [eff, held, wrote, State.updGVar,
      State.updLocal, upd, ite_true, ite_false] at hs hm hx hg ht₁ ⊢ <;>
  first
    | omega
    | (have := hg trivial; omega)
    | (have := ht₁ trivial; omega)
    | trivial
    | (intro h; first | exact h.elim | omega | (have := ht₂ h; omega) | (have := ht₁ h; omega))

/-- Before the fork, during it, after the join. -/
def Inv (x₀ : Int) (r : Rt) (σ : State) : Prop :=
  (r = .src main ∧ σ.gv "x" = x₀ ∧ σ.gv "m" = 0) ∨
  (∃ ℓ₁ k₁ ℓ₂ k₂, r = .par ℓ₁ (P k₁) ℓ₂ (P k₂) ∧ Th σ.glob ℓ₁ k₁ ∧ Th σ.glob ℓ₂ k₂ ∧
    held k₁ + held k₂ ≤ 1 ∧ σ.gv "m" = held k₁ + held k₂ ∧
    σ.gv "x" = x₀ + wrote k₁ + wrote k₂) ∨
  (r = .src (.basic .skip) ∧ σ.gv "x" = x₀ + 2)

theorem P_done {k : Nat} (h : (P k).isDone = true) : 10 ≤ k := by
  match k, h with
  | k + 10, _ => omega

theorem inv_step {F : ProcTable} {x₀ r σ r' σ'} (hi : Inv x₀ r σ)
    (h : CStep F r σ (.next r' σ')) : Inv x₀ r' σ' := by
  rcases hi with ⟨rfl, hx, hm⟩ | ⟨ℓ₁, k₁, ℓ₂, k₂, rfl, h₁, h₂, hs, hm, hx⟩ | ⟨rfl, -⟩
  · cases h
    refine .inr (.inl ⟨_, 0, _, 0, rfl, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_, ?_⟩) <;>
      simp only [held, wrote, State.gv] at hx hm ⊢ <;> simp (config := { decide := true }) [hx, hm]
  · rcases CStep.par_inv h with ⟨res₁, hc, he⟩ | ⟨res₂, hc, he⟩ | ⟨hd₁, hd₂, he⟩
    · obtain ⟨hk, hg, rfl⟩ := thread_step k₁ hc
      cases he
      obtain ⟨t₁, t₂, hs', hm', hx'⟩ := pair_step (x₀ := x₀) h₁ h₂ hs hm hx hk hg
      exact .inr (.inl ⟨_, _, _, _, rfl, t₁, t₂, hs', hm', hx'⟩)
    · obtain ⟨hk, hg, rfl⟩ := thread_step k₂ hc
      cases he
      simp only [State.gv] at hm hx
      obtain ⟨t₂, t₁, hs', hm', hx'⟩ :=
        pair_step (x₀ := x₀) h₂ h₁ (by omega) (by omega) (by omega) hk hg
      refine .inr (.inl ⟨_, _, _, _, rfl, t₁, t₂, by omega, ?_, ?_⟩) <;>
        simp only [State.gv] <;> omega
    · cases he
      have := P_done hd₁
      have := P_done hd₂
      refine .inr (.inr ⟨rfl, ?_⟩)
      simp only [wrote, State.gv] at hx ⊢
      split at hx <;> split at hx <;> omega
  · cases h

theorem inv_fault {F : ProcTable} {x₀ r σ k} (hi : Inv x₀ r σ) : ¬ CStep F r σ (.fault k) := by
  intro h
  rcases hi with ⟨rfl, -⟩ | ⟨ℓ₁, k₁, ℓ₂, k₂, rfl, -⟩ | ⟨rfl, -⟩
  · cases h
  · rcases CStep.par_inv h with ⟨res₁, hc, he⟩ | ⟨res₂, hc, he⟩ | ⟨-, -, he⟩
    · obtain ⟨-, -, rfl⟩ := thread_step k₁ hc; cases he
    · obtain ⟨-, -, rfl⟩ := thread_step k₂ hc; cases he
    · cases he
  · cases h

theorem lockedInc_holds : CHolds spec program := by
  intro σ₀ _ hpre
  refine CSafe.of_invariant (Inv (σ₀.gv "x")) (.inl ⟨rfl, rfl, hpre⟩)
    (fun _ _ _ _ hi h => inv_step hi h) (fun _ _ _ hi => inv_fault hi) ?_
  intro r σ hi hd
  rcases hi with ⟨rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨-, hx⟩
  · cases hd
  · cases hd
  · exact hx

end LHL.Conc.Examples.LockedCounter
