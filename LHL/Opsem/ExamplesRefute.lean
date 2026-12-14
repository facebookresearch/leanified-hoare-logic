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
  Opsem reference refutations.  `svBug` and `arrayMaxBuggy` through the
  interpreter: `not_holds_of_runRefutes` turns a run of the reference
  interpreter `run`, checked by `decide` in the kernel, into `¬ Holds`.
  `divProg` and `noValProg` without it: the faulting derivation is built
  by hand from the `BigStep` constructors.

  In scope: the opsem arm (`LHL.Opsem`: core, notation, and
  `LHL.Interp.Sound`, the interpreter `run` with its soundness and
  refutation lemmas).
-/
import LHL.Examples.Programs
import LHL.Opsem.Scope

namespace LHL.Opsem.Examples.Refute

open LHL LHL.Examples LHL.Interp

/-- The all-zero entry state with no arrays. -/
def zeroEntry : State := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩

/-- `x = 50` (the havoc oracle) gives `y = 100`: the assertion fails. -/
theorem svBug_not_holds : ¬ Holds safetySpec svBug :=
  not_holds_of_runRefutes (n := 10) (hs := [50]) (σ₀ := zeroEntry) (bad := fun _ => false)
    rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => nomatch h) (by decide)

/-- `n = 1`, `a = [-1]`: the buggy twin answers `0`, not an element of `a`. -/
def maxBadEntry : State :=
  ⟨⟨fun _ => 1, upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩

theorem arrayMaxBuggy_not_holds : ¬ Holds arrayMaxSpec arrayMaxBuggy := by
  have hentry : IsEntryState arrayMaxBuggy maxBadEntry := by
    refine ⟨_, _, rfl, fun ga => ?_⟩
    by_cases h : ga = "a"
    · subst h; rfl
    · simp [arrayMaxBuggy, arrayMax, findSize, upd, h, Ne.symm h]
  refine not_holds_of_runRefutes (n := 10) (hs := []) (bad := fun e => decide (e.state.loc "m" ≠ -1))
    rfl hentry (by simp [arrayMaxSpec, maxBadEntry]) (fun e hb hpost => ?_) (by decide)
  obtain ⟨-, hmem, -⟩ := hpost
  simp [maxBadEntry, upd, State.arr, State.lv] at hmem hb
  exact hb hmem

/-- Without the interpreter: the faulting run, built by hand from the
    `BigStep` constructors. -/
theorem divProg_not_holds : ¬ Holds safetySpec divProg := by
  rintro ⟨proc, hp, H⟩
  cases hp
  obtain ⟨_, he, _⟩ := H zeroEntry ⟨_, _, rfl, fun _ => rfl⟩ trivial _
    (.lassign_err (k := .divisionByZero) rfl)
  cases he

theorem noValProg_not_holds : ¬ Holds safetySpec noValProg := by
  rintro ⟨proc, hp, H⟩
  cases hp
  obtain ⟨_, he, _⟩ := H zeroEntry ⟨_, _, rfl, fun _ => rfl⟩ trivial _
    (.lcall_noval rfl rfl .skip rfl)
  cases he

end LHL.Opsem.Examples.Refute
