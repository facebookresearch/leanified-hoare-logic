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
  Smoke tests of the refutation helpers on kernel-reducible entry states:
  `LHL/Interp/Entry.lean` (`mkEntry`, `runMain`, `not_holds_of_runMain*`)
  and `LHLConc/Refute.lean` (`mkCEntry`, `not_cholds_of_*_mkCEntry`).
  Every run and every postcondition is closed by `rfl` or `decide`, and
  the helpers depend on the standard axioms only.
-/
import LHL.Interp.Entry
import LHLConc.Refute
import LHLConc.Notation
import LHLConc.Examples.RacyCounter

namespace LHL.Conc.Tests.Refute

open LHL LHL.Interp LHL.Conc

/-! ## Sequential: `mkEntry` and `runMain` -/

/-- `r := a[n]`, with `a` of length `n`: always out of bounds. -/
def oobMain : Proc := { params := [], locals := [], body := G "r" ::= A "a" (G "n") }

def oob : Program :=
  { ints := ["n", "r"], arrays := [("a", G "n")], procs := [("main", oobMain)], main := "main" }

def oobSpec : Spec := ⟨fun _ => True, fun _ _ => True⟩

-- `[5]` is padded to the declared length `2`
example : (mkEntry oob (vals [("n", 2)]) (arrs [("a", [5])])).glob.arrs "a" = [5, 0] := rfl

-- and cut to it
example : (mkEntry oob (vals [("n", 1)]) (arrs [("a", [5, 6])])).glob.arrs "a" = [5] := rfl

example : runMain oob 10 (mkEntry oob (vals [("n", 2)]) (arrs [("a", [5])])) [] =
    .done (.error .readOutOfBounds, []) := rfl

example : ¬ Holds oobSpec oob :=
  not_holds_of_runMain_error (n := 10) (hs := []) (hs' := []) (k := .readOutOfBounds)
    (gv := vals [("n", 2)]) (contents := arrs [("a", [5])]) rfl trivial rfl

/-- `r := a[0]`, claimed to give `5`. -/
def firstMain : Proc := { params := [], locals := [], body := G "r" ::= A "a" 0 }

def first : Program :=
  { ints := ["n", "r"], arrays := [("a", G "n")], procs := [("main", firstMain)],
    main := "main" }

def firstSpec : Spec := ⟨fun _ => True, fun _ e => e.state.glob.vars "r" = 5⟩

example : ¬ Holds firstSpec first :=
  not_holds_of_runMain (n := 10) (hs := [])
    (gv := vals [("n", 1)]) (contents := arrs [("a", [7])])
    (bad := fun e => decide (e.state.glob.vars "r" ≠ 5)) rfl trivial
    (fun e hb hpost => by simp only [firstSpec] at hpost; simp [hpost] at hb)
    (by decide)

/-! ## Concurrent: `mkCEntry` -/

/-- `RacyCounter`'s lost update, from `mkCEntry` instead of a hand-made
    entry state with its own `IsEntryState` proof. -/
example : ¬ CHolds Examples.RacyCounter.spec Examples.RacyCounter.program :=
  not_cholds_of_post_mkCEntry (gv := fun _ => 0) (contents := fun _ => []) rfl trivial (by
    refine Reach.step .par ?_
    refine Reach.step (.parLeft .seq) ?_
    refine Reach.step (.parLeft (.seqStep (.lassign_ok (v := 0) rfl))) ?_
    refine Reach.step (.parLeft .seqDone) ?_
    refine Reach.step (.parRight .seq) ?_
    refine Reach.step (.parRight (.seqStep (.lassign_ok (v := 0) rfl))) ?_
    refine Reach.step (.parRight .seqDone) ?_
    refine Reach.step (.parRight (.gassign_ok (v := 1) rfl)) ?_
    refine Reach.step (.parLeft (.gassign_ok (v := 1) rfl)) ?_
    refine Reach.step (.parDone rfl rfl) ?_
    exact .done rfl)
    (by unfold Examples.RacyCounter.spec; decide)

/-- One thread reading out of bounds. -/
def coob : CProgram :=
  { ints := ["n", "r"], arrays := [("a", G "n")], procs := [], locals := [],
    main := CMD (G "r" ::= A "a" (G "n")) }

def coobSpec : CSpec := ⟨fun _ => True, fun _ _ => True⟩

example : ¬ CHolds coobSpec coob :=
  not_cholds_of_fault_mkCEntry (gv := vals [("n", 2)]) (contents := fun _ => [])
    (k := .readOutOfBounds) rfl trivial (.fault (.gassign_err rfl))

/-! ## Axioms -/

/-- info: 'LHL.Interp.entryOf_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LHL.Interp.entryOf_spec

/-- info: 'LHL.Interp.not_holds_of_runMain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LHL.Interp.not_holds_of_runMain

/-- info: 'LHL.Interp.not_holds_of_runMain_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LHL.Interp.not_holds_of_runMain_error

/-- info: 'LHL.Interp.not_holds_of_runMain_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LHL.Interp.not_holds_of_runMain_post

/-- info: 'LHL.Conc.not_cholds_of_post_mkCEntry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LHL.Conc.not_cholds_of_post_mkCEntry

/-- info: 'LHL.Conc.not_cholds_of_fault_mkCEntry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LHL.Conc.not_cholds_of_fault_mkCEntry

end LHL.Conc.Tests.Refute
