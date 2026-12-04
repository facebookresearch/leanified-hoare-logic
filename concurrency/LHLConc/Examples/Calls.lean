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
  Smoke test for calls: two threads run one recursive procedure at the
  same time, each on its own frames.  `count(k)` returns `k` by
  recursion (`count(k - 1) + 1`, `0` at `k ≤ 0`); the left thread stores
  `count(1)` in `x`, the right one `count(2)` in `y`, both through the
  same local name `r`.

  `interleaved_run`: an execution in which the left thread enters its
  call, the right thread runs its whole call (two nested frames) and
  finishes, and only then the left thread's callee runs and returns.
  It ends with `x = 1` and `y = 2`: the left thread's pending frame (its
  saved locals, the `r` the value goes to) survives the right thread's
  calls, returns and writes to its own `r`.  The sequential pieces come
  from `BigStep` derivations through `ends_of_bigStep` (adequacy).
-/
import LHLConc.Notation
import LHLConc.Adequacy
import LHLConc.WfCheck

namespace LHL.Conc.Examples.Calls

open LHL LHL.Conc

/-- `count(k)`: `if k ≤ 0 then return 0 else { r := count(k - 1);
    return r + 1 }`. -/
def countBody : Cmd :=
  IF (V "k" <=? 0) (RETURN 0) ("r" ::= CALL "count" [V "k" - 1] ;; RETURN (V "r" + 1))

def count : Proc := proc ["k"] ["r"] countBody

def left : CCmd := CMD ("r" ::= CALL "count" [1] ;; G "x" ::= V "r")
def right : CCmd := CMD ("r" ::= CALL "count" [2] ;; G "y" ::= V "r")

def program : CProgram :=
  { ints := ["x", "y"], arrays := [], procs := [("count", count)], locals := ["r"],
    main := left ∥ right }

theorem program_wf : WfCProgram program := by decide

abbrev F : ProcTable := program.table

/-- `count(0)` returns `0`. -/
theorem count0 (γ : GlobalState) :
    BigStep F countBody (calleeEntry γ count [0])
      (.ok (.ret (some 0) (calleeEntry γ count [0]))) :=
  .ite_true (by rfl) (.retv_ok (by rfl))

/-- `count(k)` returns `k`, for `k = 1, 2`. -/
theorem count1 (γ : GlobalState) :
    ∃ σ', BigStep F countBody (calleeEntry γ count [1]) (.ok (.ret (some 1) σ')) ∧
      σ'.glob = γ :=
  ⟨_, .ite_false (by rfl) (.seq_ok (.lcall_ok (by rfl) (by rfl) (count0 γ)) (.retv_ok (by rfl))),
    rfl⟩

theorem count2 (γ : GlobalState) :
    ∃ σ', BigStep F countBody (calleeEntry γ count [2]) (.ok (.ret (some 2) σ')) ∧
      σ'.glob = γ := by
  obtain ⟨σ₁, h₁, hg⟩ := count1 γ
  exact ⟨_, .ite_false (by rfl)
    (.seq_ok (.lcall_ok (v := 1) (σ' := σ₁) (by rfl) (by rfl) h₁) (.retv_ok (by rfl))), hg⟩

/-- The entry state with every global `0`. -/
def σ₀ : State := { glob := { vars := fun _ => 0, arrs := fun _ => [] }, loc := fun _ => 0 }

/-- The right thread, run to its end on its own view: `count(2)` (two
    nested frames), then `y := r`. -/
theorem right_runs (γ : GlobalState) (ℓ : Var → Int) :
    ∃ τ', Steps F (.src right) { glob := γ, loc := ℓ } (.src (.basic .skip)) τ' ∧
      τ'.glob.vars "y" = 2 ∧ ∀ g, g ≠ "y" → τ'.glob.vars g = γ.vars g := by
  obtain ⟨σ₂, h₂, hg⟩ := count2 γ
  have hb : BigStep F ("r" ::= CALL "count" [2] ;; G "y" ::= V "r") { glob := γ, loc := ℓ }
      (.ok (.ok (State.updGVar { glob := σ₂.glob, loc := upd ℓ "r" 2 } "y" 2))) :=
    .seq_ok (.lcall_ok (by rfl) (by rfl) h₂) (.gassign_ok (by simp [evalExpr, upd]))
  refine ⟨_, ends_of_bigStep hb, by simp [State.updGVar, upd], ?_⟩
  intro g hne
  simp [State.updGVar, upd, hne, hg]

/-- The left thread enters `count(1)`; the right thread runs to its end;
    the left thread's callee runs and returns into its own `r`; join. -/
theorem interleaved_run :
    ∃ σ, Reach F (.src (left ∥ right)) σ₀ (.ok σ) ∧ σ.gv "x" = 1 ∧ σ.gv "y" = 2 := by
  obtain ⟨τ', hR, hy, hother⟩ := right_runs σ₀.glob σ₀.loc
  obtain ⟨σ₁, h₁, hg₁⟩ := count1 τ'.glob
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · -- fork
    refine Reach.step .par ?_
    -- left: enter count(1)
    refine Reach.step (.parLeft .seq) ?_
    refine Reach.step (.parLeft (.seqStep (.lcall (vs := [1]) (by rfl) (by rfl)))) ?_
    -- right: its whole thread
    refine Reach.of_steps (Steps.parRight (τ := { glob := σ₀.glob, loc := σ₀.loc })
      σ₀.loc _ _ hR) ?_
    -- left: the callee, from where it was entered, on the current globals
    refine Reach.of_steps (Steps.parLeft (τ := calleeEntry τ'.glob count [1]) σ₀.loc _ _
      (Steps.seq _ (Steps.frame (some "r") σ₀.loc (ends_of_bigStep h₁)))) ?_
    refine Reach.step (.parLeft (.seqStep .frameRet)) ?_
    refine Reach.step (.parLeft .seqDone) ?_
    refine Reach.step (.parLeft (.gassign_ok (v := 1) (by simp [evalExpr, upd]))) ?_
    refine Reach.step (.parDone rfl rfl) ?_
    exact .done rfl
  · simp [State.gv, State.updGVar, upd]
  · simp [State.gv, State.updGVar, upd, hg₁, hy]

end LHL.Conc.Examples.Calls
