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
  Tests of the hoare arm's loop tactics and finisher
  (`LHL/Hoare/HoareHelpers.lean`, section "Tactics"): `hoare_vcg [I₁, …]`
  (one invariant per loop, program order), `hoare_while I`, `hoare_arith`,
  and the rules `while_seq_bw`, `while_framed_bw`.  Build with
  `lake build LHL.Tests.HoareTactics`; every check is a proof or a
  `#guard_msgs`.
-/

import LHL.Hoare.HoareHelpers

namespace LHL.Tests.HoareTactics

open LHL LHL.Hoare

variable (F : ProcTable) (Γ : Contracts)

/-! ## `hoare_vcg [I]`: a loop heading a sequence leaves no `Assn` goal -/

/-- Goals: the loop's condition, then the entry condition; no stray
    precondition goal. -/
example : HoareP F Γ (fun σ => 0 ≤ σ.lv "n")
    ("i" ::= V "n" ;; WHILE (V "i" >? 0) ("i" ::= V "i" - 1) ;; "r" ::= V "i" + 1)
    (OkPost fun σ => σ.lv "r" = 1) := by
  hoare_vcg [fun σ => 0 ≤ σ.lv "i"]
  · intro σ h
    hoare_arith
  · intro σ h
    hoare_arith

-- The goals left and their order: the loop, then the entry condition.
/--
info: [hvc, hp]
-/
#guard_msgs in
example : HoareP F Γ (fun σ => 0 ≤ σ.lv "n")
    ("i" ::= V "n" ;; WHILE (V "i" >? 0) ("i" ::= V "i" - 1) ;; "r" ::= V "i" + 1)
    (OkPost fun σ => σ.lv "r" = 1) := by
  hoare_vcg [fun σ => 0 ≤ σ.lv "i"]
  run_tac do
    let gs ← Lean.Elab.Tactic.getGoals
    Lean.logInfo m!"{← gs.mapM fun g => return (← g.getTag).eraseMacroScopes.getString!}"
  all_goals intro σ h; hoare_arith

/-! ## Several loops: program order, an outer loop before its body's -/

/-- Two loops in sequence: the first invariant goes to the first loop. -/
example : HoareP F Γ (fun σ => 0 ≤ σ.lv "n")
    ("i" ::= V "n" ;; WHILE (V "i" >? 0) ("i" ::= V "i" - 1) ;;
     "j" ::= 0 ;; WHILE (V "j" <? V "n") ("j" ::= V "j" + 1))
    (OkPost fun σ => σ.lv "i" = 0 ∧ σ.lv "j" = σ.lv "n") := by
  hoare_vcg [fun σ => 0 ≤ σ.lv "i" ∧ 0 ≤ σ.lv "n",
    fun σ => σ.lv "i" = 0 ∧ 0 ≤ σ.lv "j" ∧ σ.lv "j" ≤ σ.lv "n"]
  all_goals intro σ h; hoare_arith

/-- Nested loops: the outer invariant first, then the inner one. -/
example : HoareP F Γ (fun σ => 0 ≤ σ.lv "n")
    ("i" ::= 0 ;;
     WHILE (V "i" <? V "n") (
       "j" ::= 0 ;;
       WHILE (V "j" <? V "i") ("j" ::= V "j" + 1) ;;
       "i" ::= V "i" + 1))
    (OkPost fun σ => σ.lv "i" = σ.lv "n") := by
  hoare_vcg [fun σ => 0 ≤ σ.lv "i" ∧ σ.lv "i" ≤ σ.lv "n",
    fun σ => 0 ≤ σ.lv "i" ∧ σ.lv "i" < σ.lv "n" ∧ σ.lv "j" ≤ σ.lv "i"]
  all_goals intro σ h; hoare_arith

/-- Loops in both branches of a conditional, then-branch first. -/
example : HoareP F Γ (fun σ => 0 ≤ σ.lv "n")
    (IF (V "n" >? 5) (WHILE (V "n" >? 5) ("n" ::= V "n" - 1))
       (WHILE (V "n" <? 5) ("n" ::= V "n" + 1)))
    (OkPost fun σ => σ.lv "n" = 5) := by
  hoare_vcg [fun σ => 5 ≤ σ.lv "n", fun σ => σ.lv "n" ≤ 5]
  all_goals intro σ h; hoare_arith

/-! ## Errors -/

/--
error: hoare_vcg: 1 invariant(s) unused (more invariants than loops, or a loop the rules could not reach)
-/
#guard_msgs in
example : HoareP F Γ (fun σ => 0 ≤ σ.lv "i") (WHILE (V "i" >? 0) ("i" ::= V "i" - 1))
    (OkPost fun σ => σ.lv "i" = 0) := by
  hoare_vcg [fun σ => 0 ≤ σ.lv "i", fun σ => True]

/-! ## `hoare_while I` -/

/-- A loop heading a sequence, the precondition being the invariant. -/
example : HoareP F Γ (fun σ => 0 ≤ σ.lv "i")
    (WHILE (V "i" >? 0) ("i" ::= V "i" - 1) ;; "r" ::= V "i")
    (OkPost fun σ => σ.lv "r" = 0) := by
  hoare_while (fun σ => 0 ≤ σ.lv "i")
  intro σ h
  hoare_arith

/-- A precondition other than the invariant: the goals are the loop's
    condition, then the entry implication. -/
example : HoareP F Γ (fun σ => σ.lv "i" = 7)
    (WHILE (V "i" >? 0) ("i" ::= V "i" - 1) ;; "r" ::= V "i")
    (OkPost fun σ => σ.lv "r" = 0) := by
  hoare_while (fun σ => 0 ≤ σ.lv "i")
  · intro σ h
    hoare_arith
  · intro σ h
    hoare_arith

/-- A bare loop goal left by plain `hoare_vcg`. -/
example : HoareP F Γ (fun σ => 0 ≤ σ.lv "n")
    ("i" ::= V "n" ;; WHILE (V "i" >? 0) ("i" ::= V "i" - 1))
    (OkPost fun σ => σ.lv "i" = 0) := by
  hoare_vcg
  · hoare_while (fun σ => 0 ≤ σ.lv "i")
    intro σ h
    hoare_arith
  · intro σ h
    hoare_arith

/-! ## `hoare_arith`: both spellings at once -/

example (σ : State) (n : Int) (h₁ : 0 ≤ σ.lv "i") (h₂ : σ.loc "i" < σ.glob.vars "n")
    (h₃ : σ.gv "n" = n) : σ.lv "i" + 1 ≤ n ∧ 0 ≤ σ.loc "i" + 1 := by
  hoare_arith

example (σ : State) (l : List Int) (h₂ : σ.glob.arrs "a" = l) (k : Nat) :
    (σ.arr "a")[k]?.getD 0 = l[k]?.getD 0 := by
  hoare_arith [h₂]

/-! ## `while_framed_bw`: the frame as a hypothesis of the loop condition -/

/-- `n` is not written by the loop: the invariant leaves it out, the
    frame gives it back. -/
example : HoareP F Γ (fun σ => 0 ≤ σ.lv "n")
    ("i" ::= 0 ;; WHILE (V "i" <? V "n") ("i" ::= V "i" + 1))
    (OkPost fun σ => σ.lv "i" = σ.lv "n") := by
  apply strengthen
  apply HoareP.seq
  · exact lassign_bw
  · apply while_framed_bw (fun σe σ => 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σe.loc "n")
    intro σe
    hoare_bw
  · intro σ h
    hoare_simp
    refine ⟨by omega, fun τ hτ hτn hag => ?_⟩
    have hn := hag.loc (x := "n") (by decide)
    hoare_arith

end LHL.Tests.HoareTactics
