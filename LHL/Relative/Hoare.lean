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
  From a wp derivation to a Hoare derivation (untrusted; outside every
  arm scope: no task template imports it).

  A wp derivation from each state of `P` gives a Hoare derivation from
  `P`, under the same procedure table `F` and the same contract table
  `Γ` (any `Γ`): the Hoare rules need one intermediate assertion per
  `seq` and one invariant per loop, and the semantic ones are the wp
  derivations themselves (`fun τ => WpD F Γ c₂ Q τ`, and
  `fun τ => WpD F Γ (.whileDo b c) Q τ`).

  * `hoareP_of_wp`: commands.
  * `procHoare_of_procWp`: the per-procedure statement
    (`ProcWp Γ s F p → ProcHoare Γ s F p`).
  * `mainHoare_of_programWp`: the statement of a driver's `main`
    (`ProgramWp Γ s P → MainHoare Γ s P`).
-/

import LHL.WP.WPHelpers
import LHL.Hoare.Hoare

namespace LHL.Relative

open LHL LHL.WP

variable {F : ProcTable} {Γ : Contracts}

/-- **wp → Hoare, for commands.**  A wp derivation of `c` toward `Q` from
    every state of `P` gives a Hoare derivation of `{P} c {Q}`, under the
    same tables. -/
theorem hoareP_of_wp : ∀ (c : Cmd) {P : Assn} {Q : Exit → Prop},
    (∀ σ, P σ → WpD F Γ c Q σ) → Hoare.HoareP F Γ P c Q := by
  intro c
  induction c with
  | skip =>
      intro P Q h
      exact .skip fun σ hP => by cases h σ hP with | skip hq => exact hq
  | lassign x e =>
      intro P Q h
      exact .lassign fun σ hP => by cases h σ hP with | lassign he hq => exact ⟨_, he, hq⟩
  | gassign gx e =>
      intro P Q h
      exact .gassign fun σ hP => by cases h σ hP with | gassign he hq => exact ⟨_, he, hq⟩
  | store ga idx val =>
      intro P Q h
      exact .store fun σ hP => by
        cases h σ hP with
        | store hi hv h0 hlt hq => exact ⟨_, _, hi, hv, h0, hlt, hq⟩
  | havocL x =>
      intro P Q h
      exact .havocL fun σ hP => by cases h σ hP with | havocL hq => exact hq
  | havocG gx =>
      intro P Q h
      exact .havocG fun σ hP => by cases h σ hP with | havocG hq => exact hq
  | assert b =>
      intro P Q h
      exact .assert fun σ hP => by cases h σ hP with | assert hb hq => exact ⟨hb, hq⟩
  | assume b =>
      intro P Q h
      exact .assume fun σ hP => by
        cases h σ hP with
        | assume_true hb hq => exact ⟨true, hb, fun _ => hq⟩
        | assume_false hb => exact ⟨false, hb, fun h => nomatch h⟩
  | ret =>
      intro P Q h
      exact .ret fun σ hP => by cases h σ hP with | ret hq => exact hq
  | retv e =>
      intro P Q h
      exact .retv fun σ hP => by cases h σ hP with | retv he hq => exact ⟨_, he, hq⟩
  | call p args =>
      intro P Q h
      exact .call fun σ hP => by
        cases h σ hP with
        | call ha hp hpre hpost => exact ⟨_, _, ha, hp, hpre, hpost⟩
  | lcall x p args =>
      intro P Q h
      exact .lcall fun σ hP => by
        cases h σ hP with
        | lcall ha hp hpre hpost => exact ⟨_, _, ha, hp, hpre, hpost⟩
  | seq c₁ c₂ ih₁ ih₂ =>
      intro P Q h
      refine .seq (R := fun τ => WpD F Γ c₂ Q τ) (ih₁ fun σ hP => ?_) (ih₂ fun _ hτ => hτ)
      cases h σ hP with
      | seq M d₁ d₂ =>
          refine d₁.conseq fun e he => ?_
          cases e with
          | ok τ => exact d₂ τ he
          | ret mv τ => exact he
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro P Q h
      refine .ite (fun σ hP => ?_) (ih₁ fun σ hσ => ?_) (ih₂ fun σ hσ => ?_)
      · cases h σ hP with
        | ite_true hb _ => exact ⟨_, hb⟩
        | ite_false hb _ => exact ⟨_, hb⟩
      · obtain ⟨hP, hb⟩ := hσ
        cases h σ hP with
        | ite_true _ d => exact d
        | ite_false hb' _ => rw [hb] at hb'; cases hb'
      · obtain ⟨hP, hb⟩ := hσ
        cases h σ hP with
        | ite_true hb' _ => rw [hb] at hb'; cases hb'
        | ite_false _ d => exact d
  | whileDo b c ih =>
      intro P Q h
      refine .whileDo (I := fun τ => WpD F Γ (.whileDo b c) Q τ) h
        (fun τ hτ => ?_) (ih fun τ hτ => ?_) (fun τ hτ hb => ?_)
      · cases hτ with
        | whileDo I hI hg _ _ => exact hg τ hI
      · obtain ⟨hτ, hb⟩ := hτ
        cases hτ with
        | whileDo I hI hg hbody hexit =>
            refine (hbody τ hI hb).conseq fun e he => ?_
            cases e with
            | ok τ' => exact .whileDo I he hg hbody hexit
            | ret mv τ' => exact he
      · cases hτ with
        | whileDo I hI _ _ hexit => exact hexit τ hI hb

/-- **wp → Hoare, per procedure**, for any contract table `Γ`: the
    statement of a per-procedure wp task gives the statement of the Hoare
    task of the same procedure. -/
theorem procHoare_of_procWp {s : Contract} {p : PName} (h : ProcWp Γ s F p) :
    Hoare.ProcHoare Γ s F p := by
  obtain ⟨proc, hp, hd⟩ := h
  exact ⟨proc, hp, fun i hlen hpre =>
    hoareP_of_wp _ fun σ hσ => by rw [hσ]; exact hd i hlen hpre⟩

/-- **wp → Hoare, for `main`**, for any contract table `Γ`. -/
theorem mainHoare_of_programWp {s : Spec} {P : Program} (h : ProgramWp Γ s P) :
    Hoare.MainHoare Γ s P := by
  obtain ⟨proc, hp, hd⟩ := h
  exact ⟨proc, hp, fun σ₀ hentry hpre =>
    hoareP_of_wp _ fun σ hσ => by rw [hσ]; exact hd σ₀ hentry hpre⟩

end LHL.Relative
