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
  Regression tests of the wp tactics (`LHL/WP/WPHelpers.lean`): the one
  state form (`wp_steps`, `wp_eval`), `wp_arith`, nested loops under
  `wp_while` and calls under `wp_call`, what `wp_steps`, `wp_while` and
  `wp_if` say when symbolic execution is stuck, and a loop proved in its
  own lemma (`okOnly`, `WpD.seq_ok`).
  Run: `lake build LHL.Tests.WPTactics` (no error: all pass).
-/
import LHL.WP.WPHelpers
import LHL.Examples.WP

namespace LHL.Tests.WPTactics

open LHL LHL.WP

variable {F : ProcTable} {Γ : Contracts}

/-! ## One state form -/

/-- `wp_steps` leaves the state as a chain of updates over the state it
    started from, each value reading that state (no record, no read
    through an update). -/
example (σ : State) :
    WpD F Γ ("i" ::= V "x" + 1 ;; "j" ::= V "i" * 2 ;; WHILE (V "j" <? 3) ("j" ::= V "j" + 1))
      (fun _ => True) σ := by
  wp_steps
  guard_target =ₛ WpD F Γ (WHILE (V "j" <? 3) ("j" ::= V "j" + 1)) (fun _ => True)
    ((σ.updLocal "i" (σ.loc "x" + 1)).updLocal "j" ((σ.loc "x" + 1) * 2))
  exact .whileDo (fun _ => True) trivial (fun _ _ => ⟨_, rfl⟩) (fun _ _ _ => .lassign rfl trivial)
    fun _ _ _ => trivial

/-- A second write to a name right after the first replaces it; globals
    and arrays sit below the locals. -/
example (σ : State) :
    WpD F Γ (G "g" ::= 1 ;; "i" ::= 2 ;; "i" ::= V "i" + 1 ;; WHILE (V "i" <? 3) SKIP)
      (fun _ => True) σ := by
  wp_steps
  guard_target =ₛ WpD F Γ (WHILE (V "i" <? 3) SKIP) (fun _ => True)
    ((σ.updGVar "g" 1).updLocal "i" 3)
  exact .whileDo (fun _ => True) trivial (fun _ _ => ⟨_, rfl⟩) (fun _ _ _ => .skip trivial)
    fun _ _ _ => trivial

/-- `wp_vc` (and `wp_eval`) fold the records they compute on back into
    update chains where a state of the program stands (here the state of
    the loop left as an atom); a record under another function stays. -/
example (σ : State) :
    WpD F Γ ("i" ::= V "x" + 1 ;; G "g" ::= V "i" ;; WHILE (V "i" <? 3) SKIP) (fun _ => True) σ := by
  wp_vc
  guard_target =ₛ WpD F Γ (WHILE (V "i" <? .lit 3) SKIP) (fun _ => True)
    ((σ.updGVar "g" (σ.loc "x" + 1)).updLocal "i" (σ.loc "x" + 1))
  exact .whileDo (fun _ => True) trivial (fun _ _ => ⟨_, rfl⟩) (fun _ _ _ => .skip trivial)
    fun _ _ _ => trivial

/-! ## `wp_arith` -/

/-- Hypotheses in the specification's spelling (`σ.lv`, `σ.gv`, `σ.arr`)
    and a goal in the rules' spelling, through updates: one form, then
    `omega`. -/
example (σ : State) (h : σ.lv "i" < σ.gv "n") (hn : (σ.arr "a").length = (σ.gv "n").toNat) :
    ((σ.updLocal "i" (σ.loc "i" + 1)).loc "i").toNat ≤ (σ.glob.arrs "a").length := by
  wp_arith

/-- `wp_arith [h, …]` unfolds what it is given first; `grind` takes what
    `omega` cannot (here a non-linear fact used as is). -/
example (x y : Int) (σ : State) (hx : σ.lv "x" = x) (h : x * y = 6) :
    (σ.updLocal "p" (σ.loc "x" * y)).loc "p" = 6 := by
  wp_arith [hx]

/-! ## Nested loops -/

/-- A loop in a loop body: each `wp_while` tags its own four goals, so
    the inner one works under bullets as well as under `case`. -/
example (σ : State) :
    WpD F Γ ("i" ::= 0 ;;
        WHILE (V "i" <? 3) ("j" ::= 0 ;; WHILE (V "j" <? 3) ("j" ::= V "j" + 1) ;;
          "i" ::= V "i" + 1) ;;
        "r" ::= V "i")
      (fun e => e.state.lv "r" = 3) σ := by
  wp_step
  wp_while (fun τ => 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ 3)
  · wp_arith
  · intro τ _; exact ⟨_, rfl⟩
  · intro τ hI hb
    wp_step
    wp_while (fun υ => 0 ≤ υ.loc "i" ∧ υ.loc "i" < 3)
    · wp_vc at hb; wp_arith
    · intro υ _; exact ⟨_, rfl⟩
    · intro υ _ hb'
      wp_vc at hb' ⊢
      omega
    · intro υ _ hb'
      wp_vc at hb' ⊢
      omega
  · intro τ _ hb
    wp_vc at hb ⊢
    omega

/-- The same with `case`: the inner `exit` is the inner loop's. -/
example (σ : State) :
    WpD F Γ (WHILE (V "i" <? 3) (WHILE (V "j" <? 3) ("j" ::= V "j" + 1) ;; "i" ::= V "i" + 1))
      (fun _ => True) σ := by
  wp_while (fun _ => True)
  case init => trivial
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    intro τ _ _
    wp_while (fun _ => True)
    case init => trivial
    case guard => intro υ _; exact ⟨_, rfl⟩
    case body => intro υ _ _; wp_vc
    case exit => intro υ _ _; wp_vc
  case exit => intro τ _ _; trivial

/-- Calls in a continuation, under bullets: each `wp_call` tags its own
    goals. -/
example : ProgramProvable Examples.counterSpec Examples.counterProg := by
  refine programProvable_of_specs WP.Examples.counter_procWp ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  wp_steps
  wp_call
  · intro γ₁ h₁
    wp_call
    · intro γ₂ h₂
      subst h₁ h₂
      wp_vc [Examples.counterSpec, State.gv]

/-! ## Where symbolic execution is stuck -/

/--
info: wp_steps stopped at
  Cmd.lassign { name := "t" } (A { name := "a" } (V { name := "i" }))
its evaluation needs
  0 ≤ σ.loc { name := "i" } ∧ (σ.loc { name := "i" }).toNat < (σ.glob.arrs { name := "a" }).length
which follows from the hypotheses (`wp_arith`) but not by computation: prove it as `h`, then `wp_steps [h]`
-/
#guard_msgs in
example (σ : State) (hlen : (σ.arr "a").length = 4) (hi : σ.lv "i" = 2) :
    WpD F Γ ("t" ::= A "a" (V "i") ;; ASSERT (V "t" ==? V "t")) (fun _ => True) σ := by
  wp_steps
  have h : 0 ≤ σ.loc "i" ∧ (σ.loc "i").toNat < (σ.glob.arrs "a").length := by wp_arith
  wp_steps [h]
  trivial

/--
info: wp_steps stopped at
  Cmd.lassign { name := "q" } (V { name := "x" } / V { name := "d" })
its evaluation needs
  ¬σ.loc { name := "d" } = 0
which is not settled by computation: prove it as `h`, then `wp_steps [h]`
---
error: wp_while: the first command of the goal is
  Cmd.lassign { name := "q" } (V { name := "x" } / V { name := "d" })
not a loop (`WHILE`); symbolic execution (`wp_steps`) stops there: its evaluation needs
  ¬σ.loc { name := "d" } = 0
which is not settled by computation: prove it as `h`, then `wp_steps [h]`
Step to it first (`wp_steps`, `wp_step [h, …]`, `wp_if`).
-/
#guard_msgs in
example (σ : State) :
    WpD F Γ ("i" ::= 0 ;; "q" ::= V "x" / V "d" ;; WHILE (V "i" <? 3) ("i" ::= V "i" + 1))
      (fun _ => True) σ := by
  wp_steps
  wp_while (fun _ => True)

/--
error: wp_if: the first command of the goal is
  WHILE (V { name := "i" } <? 3) (Cmd.lassign { name := "i" } (V { name := "i" } + 1))
not an `IF`/`WHEN`
Step to it first (`wp_steps`, `wp_step [h, …]`, `wp_if`).
-/
#guard_msgs in
example (σ : State) :
    WpD F Γ (WHILE (V "i" <? 3) ("i" ::= V "i" + 1) ;; WHEN (V "i" <? 3) SKIP)
      (fun _ => True) σ := by
  wp_if

/--
info: wp_steps stopped at
  Cmd.store { name := "a" } (-1) 0
it faults here
-/
#guard_msgs in
example (σ : State) (hF : False) :
    WpD F Γ ("a"⟦-1⟧ ::= 0 ;; SKIP) (fun _ => True) σ := by
  wp_steps
  exact hF.elim

/-! ## A loop as a lemma -/

/-- The loop `i := i + 1` while `i < n`, from `i ≤ n`: it falls through
    with `i = n`, `n` and `r` unchanged. -/
def countUp : Cmd := WHILE (V "i" <? V "n") ("i" ::= V "i" + 1)

theorem countUp_wp (σ : State) (h0 : σ.loc "i" ≤ σ.loc "n") :
    WpD F Γ countUp (okOnly fun τ =>
      τ.loc "i" = σ.loc "n" ∧ τ.loc "n" = σ.loc "n" ∧ τ.loc "r" = σ.loc "r") σ := by
  wp_while (fun τ => τ.loc "i" ≤ τ.loc "n" ∧ τ.loc "n" = σ.loc "n" ∧ τ.loc "r" = σ.loc "r")
  case init => exact ⟨h0, rfl, rfl⟩
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body => intro τ hI hb; wp_vc at hb ⊢; omega
  case exit => intro τ hI hb; wp_vc at hb ⊢; omega

/-- The lemma used where the loop stands (`WpD.seq_ok`), twice. -/
example (σ : State) (hn : 0 ≤ σ.lv "n") :
    WpD F Γ ("i" ::= 0 ;; countUp ;; "r" ::= V "i" ;; "i" ::= 0 ;; countUp)
      (fun e => e.state.lv "r" = σ.lv "n" ∧ e.state.lv "i" = σ.lv "n") σ := by
  wp_step
  refine WpD.seq_ok (countUp_wp _ (by wp_arith)) fun τ ⟨hi, hn', _⟩ => ?_
  wp_steps
  refine WpD.ok_conseq (countUp_wp _ (by wp_arith)) fun υ ⟨hi', hn'', hr'⟩ => ?_
  wp_arith

end LHL.Tests.WPTactics
