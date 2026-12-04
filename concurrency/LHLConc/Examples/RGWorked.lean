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
  A worked example of a rely-guarantee derivation, `ProgramProvable`:
  two threads each increment a shared counter in one atomic step, and
  every interleaving ends with the counter raised by two.

  It imports only `LHLConc.Scope.RG`, as a task does.  The ghost records
  each thread's contribution; each thread relies on the other keeping its
  contribution and the invariant `x = x₀ + contributions`, and guarantees
  the same.  The atomic body is proved by a WP derivation
  (`AtomicPost.of_wp`, here one `WpD.gassign`; a body with loops takes the
  WP calculus's invariant rules).  The program is not a benchmark task.
-/
import LHLConc.Scope.RG

namespace LHL.Conc.Examples.RGWorked

open LHL LHL.Conc LHL.Conc.RG

/-- `x := x + 1`, on the global `x`. -/
def inc : Cmd := G "x" ::= G "x" + 1

def program : CProgram :=
  { ints := ["x"], arrays := [], procs := [], locals := [], main := ATOMIC inc ∥ ATOMIC inc }

/-- The counter ends two above where it started. -/
def spec : CSpec := ⟨fun _ => True, fun σ₀ σ => σ.gv "x" = σ₀.gv "x" + 2⟩

/-- The ghost: the left thread's contribution, the right one's. -/
abbrev Gh := Int × Int

/-- `x` is its entry value plus both contributions. -/
def Inv (x₀ : Int) (g : Gh) (γ : GlobalState) : Prop := γ.vars "x" = x₀ + g.1 + g.2

/-- The left thread's guarantee (the right one's rely): the right
    contribution stays, the invariant is kept. -/
def GL (x₀ : Int) : Act Gh := fun g γ g' γ' => g'.2 = g.2 ∧ (Inv x₀ g γ → Inv x₀ g' γ')

/-- The right thread's guarantee (the left one's rely). -/
def GR (x₀ : Int) : Act Gh := fun g γ g' γ' => g'.1 = g.1 ∧ (Inv x₀ g γ → Inv x₀ g' γ')

/-- The left thread has contributed `d`. -/
def AtL (x₀ d : Int) : GAssn Gh := fun g σ => g.1 = d ∧ Inv x₀ g σ.glob

/-- The right thread has contributed `d`. -/
def AtR (x₀ d : Int) : GAssn Gh := fun g σ => g.2 = d ∧ Inv x₀ g σ.glob

theorem atL_stable {x₀ d : Int} : Stable (GR x₀) (AtL x₀ d) := by
  rintro g σ g' γ' ⟨hd, hI⟩ ⟨h1, hinv⟩
  exact ⟨h1 ▸ hd, hinv hI⟩

theorem atR_stable {x₀ d : Int} : Stable (GL x₀) (AtR x₀ d) := by
  rintro g σ g' γ' ⟨hd, hI⟩ ⟨h2, hinv⟩
  exact ⟨h2 ▸ hd, hinv hI⟩

/-- The body has no call: any table is valid for it, the one that admits
    no call included. -/
theorem valid_unusable (F : ProcTable) : LHL.WP.Valid F (fun _ => Contract.unusable) :=
  fun _ _ _ _ hpre => False.elim hpre

theorem left_rg {F : ProcTable} {Γ : RGTable Gh} (x₀ : Int) :
    Triple F Γ (GR x₀) (GL x₀) (AtL x₀ 0) (ATOMIC inc) (AtL x₀ 1) (fun _ => AtL x₀ 1) := by
  refine Triple.atomic atL_stable (by simp [inc, Cmd.mayRet]) fun g σ ⟨hd, hI⟩ => ?_
  refine AtomicPost.of_wp (valid_unusable F) (.gassign rfl ?_)
  refine ⟨(g.1 + 1, g.2), .of_gu ⟨rfl, fun _ => ?_⟩, ?_, ?_⟩ <;>
    simp [Inv, State.updGVar, upd] at hI ⊢ <;> omega

theorem right_rg {F : ProcTable} {Γ : RGTable Gh} (x₀ : Int) :
    Triple F Γ (GL x₀) (GR x₀) (AtR x₀ 0) (ATOMIC inc) (AtR x₀ 1) (fun _ => AtR x₀ 1) := by
  refine Triple.atomic atR_stable (by simp [inc, Cmd.mayRet]) fun g σ ⟨hd, hI⟩ => ?_
  refine AtomicPost.of_wp (valid_unusable F) (.gassign rfl ?_)
  refine ⟨(g.1, g.2 + 1), .of_gu ⟨rfl, fun _ => ?_⟩, ?_, ?_⟩ <;>
    simp [Inv, State.updGVar, upd] at hI ⊢ <;> omega

/-- The start: no contribution yet. -/
def Start (σ₀ : State) : GAssn Gh := fun g σ => g = (0, 0) ∧ Inv (σ₀.gv "x") g σ.glob

theorem program_provable : ProgramProvable spec program := by
  refine ⟨Gh, RGTable.empty, ⊥, ⊤, Start, Valid.empty, ?_, fun σ₀ _ _ => ?_⟩
  · intro σ₀ _ _
    exact ⟨(0, 0), rfl, by simp [Inv, State.gv]⟩
  · refine Triple.par (left_rg (σ₀.gv "x")) (right_rg (σ₀.gv "x")) atL_stable atR_stable
      (Act.bot_sup_le (Act.le_refl _)) (Act.bot_sup_le (Act.le_refl _)) (Act.le_top _) Stable.bot
      (fun g σ ⟨hg, hI⟩ => ⟨⟨by rw [hg], hI⟩, ⟨by rw [hg], hI⟩⟩) ?_
    rintro g σ ℓ ⟨h1, hI⟩ ⟨h2, -⟩
    simp only [spec, Inv, State.gv] at hI ⊢
    omega

end LHL.Conc.Examples.RGWorked
