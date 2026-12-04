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
  Smoke test: `LockedCounter.lean` without the lock.  Each thread reads
  the counter `x` into its local `t`, then writes `t + 1`; an
  interleaving in which both read before either writes loses an update
  and ends with `x` raised by one only.  `racyInc_not_holds` refutes
  the specification by that execution, written out step by step; the
  two threads' `t` are distinct locals (each keeps its own copy in the
  `par` node), which is what makes the lost update possible.
-/
import LHLConc.Notation
import LHLConc.Lemmas
import LHLConc.WfCheck

namespace LHL.Conc.Examples.RacyCounter

open LHL LHL.Conc

/-- `t := x; x := t + 1`, no lock. -/
def thread : CCmd := CMD ("t" ::= G "x" ;; G "x" ::= V "t" + 1)

def main : CCmd := thread ∥ thread

def program : CProgram :=
  { ints := ["x"], arrays := [], procs := [], locals := ["t"], main }

/-- The counter ends two above where it started. -/
def spec : CSpec := ⟨fun _ => True, fun σ₀ σ => σ.gv "x" = σ₀.gv "x" + 2⟩

theorem program_wf : WfCProgram program := by decide

/-- The entry state with every global `0`. -/
def σ₀ : State := { glob := { vars := fun _ => 0, arrs := fun _ => [] }, loc := fun _ => 0 }

theorem entry : program.IsEntryState σ₀ :=
  ⟨_, _, rfl, fun _ => rfl⟩

/-- Both threads read `x = 0`, then both write `1`. -/
theorem lost_update :
    ∃ σ, Reach program.table (.src main) σ₀ (.ok σ) ∧ σ.gv "x" = 1 := by
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · -- fork
    refine Reach.step .par ?_
    -- left: t := x (reads 0)
    refine Reach.step (.parLeft .seq) ?_
    refine Reach.step (.parLeft (.seqStep (.lassign_ok (v := 0) rfl))) ?_
    refine Reach.step (.parLeft .seqDone) ?_
    -- right: t := x (reads 0), then x := t + 1
    refine Reach.step (.parRight .seq) ?_
    refine Reach.step (.parRight (.seqStep (.lassign_ok (v := 0) rfl))) ?_
    refine Reach.step (.parRight .seqDone) ?_
    refine Reach.step (.parRight (.gassign_ok (v := 1) rfl)) ?_
    -- left: x := t + 1, with its own t = 0
    refine Reach.step (.parLeft (.gassign_ok (v := 1) rfl)) ?_
    -- join
    refine Reach.step (.parDone rfl rfl) ?_
    exact .done rfl
  · rfl

theorem racyInc_not_holds : ¬ CHolds spec program := by
  intro h
  obtain ⟨σ, hr, hx⟩ := lost_update
  obtain ⟨σ', he, hq⟩ := h σ₀ entry trivial _ hr
  cases he
  simp only [spec, σ₀, State.gv] at hq hx
  omega

end LHL.Conc.Examples.RacyCounter
