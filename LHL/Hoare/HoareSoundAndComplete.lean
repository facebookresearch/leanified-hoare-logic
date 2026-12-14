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
  The metatheory of the Hoare method: soundness and relative
  completeness against the big-step semantics of `LHL/Core.lean`
  (untrusted; trusts nothing beyond Core, no well-formedness hypothesis
  anywhere).  NOT given in tasks: no hoare-arm template's import closure
  contains this module (`LHL/Tests/HoareScope.lean`).

  * Soundness.  `sound`: under a valid contract table, a derivable triple
    is safe: no execution faults and every exit satisfies the
    postcondition.  The proof is by induction on the execution, not on
    the derivation: the induction hypothesis for a callee's body (from
    `Valid`) and for the rest of a loop is exactly what the rules
    provide, so recursion needs no extra argument.  Program and procedure
    level: `holds_of_hoare`, `holds_of_specs`, `procHolds_of_specs`,
    `holds_of_programProvable`.
  * Relative completeness.  `complete`: every safe triple is derivable
    under the exact contracts (`ExactContracts`, `LHL/Logic/Contracts.lean`:
    a procedure may be called where its body is safe, and its exits are
    the ones the body reaches).  Assertions are arbitrary Lean
    propositions, so the semantic weakest precondition is always
    expressible: the proof is by induction on the command, with the
    safety predicate itself as the intermediate assertion of a sequence
    and as the loop invariant.  At a call, safety supplies the callee: an
    undefined one faults (`undefinedProcedure`), and a value-less return
    under `x := p(…)` faults (`noReturnValue`).  `exact_valid`: the exact
    contracts are valid (the call case of `complete` never uses validity,
    so this is not circular, even for recursive procedures).
  * `programProvable_iff_holds`: the task statement of the hoare arm,
    `ProgramProvable s prog` (`LHL/Hoare/Hoare.lean`), is equivalent to
    `Holds s prog`.  `holds_iff_derivable` is the same with the table
    fixed to the exact contracts.
  * Mixing methods: `Discharged` tables (each admitted call met by a
    derivation or by `Safe`, for instance from a `ProcHolds` proved by
    another method), `sound_discharged`, the `*_lib` front-ends, and
    calls under an exact contract (`call_exact`, `lcall_exact`).  Every
    lemma of this section lets a `Safe` proof stand in for a derivation.
-/

import LHL.Hoare.HoareHelpers
import LHL.Logic.Contracts

namespace LHL.Hoare

open LHL

/-! ## Soundness -/

/-- The core of soundness, by induction on the execution. -/
theorem sound_step {F : ProcTable} {Γ : Contracts} (hΓ : Valid F Γ)
    {c : Cmd} {σ : State} {o : Except Fault Exit} (hstep : BigStep F c σ o) :
    ∀ (P : Assn) (Q : Exit → Prop), HoareP F Γ P c Q → P σ →
      ∃ e, o = .ok e ∧ Q e := by
  induction hstep with
  | skip =>
      intro P Q hH hP
      cases hH with
      | skip h => exact ⟨_, rfl, h _ hP⟩
  | lassign_ok he =>
      intro P Q hH hP
      cases hH with
      | lassign h =>
          obtain ⟨v, he', hQ⟩ := h _ hP
          rw [he] at he'; cases he'; exact ⟨_, rfl, hQ⟩
  | lassign_err he =>
      intro P Q hH hP
      cases hH with
      | lassign h => obtain ⟨v, he', -⟩ := h _ hP; rw [he] at he'; cases he'
  | gassign_ok he =>
      intro P Q hH hP
      cases hH with
      | gassign h =>
          obtain ⟨v, he', hQ⟩ := h _ hP
          rw [he] at he'; cases he'; exact ⟨_, rfl, hQ⟩
  | gassign_err he =>
      intro P Q hH hP
      cases hH with
      | gassign h => obtain ⟨v, he', -⟩ := h _ hP; rw [he] at he'; cases he'
  | store_ok hi hv _ _ =>
      intro P Q hH hP
      cases hH with
      | store h =>
          obtain ⟨i, v, hi', hv', -, -, hQ⟩ := h _ hP
          rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'
          exact ⟨_, rfl, hQ⟩
  | store_oob hi hv hn =>
      intro P Q hH hP
      cases hH with
      | store h =>
          obtain ⟨i, v, hi', hv', h0, hlt, -⟩ := h _ hP
          rw [hi] at hi'; cases hi'
          exact absurd ⟨h0, hlt⟩ hn
  | store_err_idx hi =>
      intro P Q hH hP
      cases hH with
      | store h => obtain ⟨i, v, hi', -⟩ := h _ hP; rw [hi] at hi'; cases hi'
  | store_err_val hi hv =>
      intro P Q hH hP
      cases hH with
      | store h => obtain ⟨i, v, -, hv', -⟩ := h _ hP; rw [hv] at hv'; cases hv'
  | havocL v =>
      intro P Q hH hP
      cases hH with
      | havocL h => exact ⟨_, rfl, h _ hP v⟩
  | havocG v =>
      intro P Q hH hP
      cases hH with
      | havocG h => exact ⟨_, rfl, h _ hP v⟩
  | assert_ok _ =>
      intro P Q hH hP
      cases hH with
      | assert h => exact ⟨_, rfl, (h _ hP).2⟩
  | assert_false hb =>
      intro P Q hH hP
      cases hH with
      | assert h => rw [(h _ hP).1] at hb; cases hb
  | assert_err hb =>
      intro P Q hH hP
      cases hH with
      | assert h => rw [(h _ hP).1] at hb; cases hb
  | assume_ok hb =>
      intro P Q hH hP
      cases hH with
      | assume h =>
          obtain ⟨bv, hb', hQ⟩ := h _ hP
          rw [hb] at hb'; cases hb'; exact ⟨_, rfl, hQ rfl⟩
  | assume_err hb =>
      intro P Q hH hP
      cases hH with
      | assume h => obtain ⟨bv, hb', -⟩ := h _ hP; rw [hb] at hb'; cases hb'
  | ret =>
      intro P Q hH hP
      cases hH with
      | ret h => exact ⟨_, rfl, h _ hP⟩
  | retv_ok he =>
      intro P Q hH hP
      cases hH with
      | retv h =>
          obtain ⟨v, he', hQ⟩ := h _ hP
          rw [he] at he'; cases he'; exact ⟨_, rfl, hQ⟩
  | retv_err he =>
      intro P Q hH hP
      cases hH with
      | retv h => obtain ⟨v, he', -⟩ := h _ hP; rw [he] at he'; cases he'
  | call_err_args ha =>
      intro P Q hH hP
      cases hH with
      | call h => obtain ⟨vs, proc, ha', -⟩ := h _ hP; rw [ha] at ha'; cases ha'
  | call_undef ha hp =>
      intro P Q hH hP
      cases hH with
      | call h => obtain ⟨vs, proc, -, hp', -⟩ := h _ hP; rw [hp] at hp'; cases hp'
  | call_err_body ha hp _ ihbody =>
      intro P Q hH hP
      cases hH with
      | call h =>
          obtain ⟨vs, proc, ha', hp', hpre, -⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, -⟩ := ihbody _ _ (hΓ _ _ _ hp hpre) rfl
          cases he
  | call_ok ha hp _ ihbody =>
      intro P Q hH hP
      cases hH with
      | call h =>
          obtain ⟨vs, proc, ha', hp', hpre, hpost⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, hq⟩ := ihbody _ _ (hΓ _ _ _ hp hpre) rfl
          cases he
          exact ⟨_, rfl, hpost _ hq⟩
  | lcall_err_args ha =>
      intro P Q hH hP
      cases hH with
      | lcall h => obtain ⟨vs, proc, ha', -⟩ := h _ hP; rw [ha] at ha'; cases ha'
  | lcall_undef ha hp =>
      intro P Q hH hP
      cases hH with
      | lcall h => obtain ⟨vs, proc, -, hp', -⟩ := h _ hP; rw [hp] at hp'; cases hp'
  | lcall_err_body ha hp _ ihbody =>
      intro P Q hH hP
      cases hH with
      | lcall h =>
          obtain ⟨vs, proc, ha', hp', hpre, -⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, -⟩ := ihbody _ _ (hΓ _ _ _ hp hpre) rfl
          cases he
  | lcall_ok ha hp _ ihbody =>
      intro P Q hH hP
      cases hH with
      | lcall h =>
          obtain ⟨vs, proc, ha', hp', hpre, hpost⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, hq⟩ := ihbody _ _ (hΓ _ _ _ hp hpre) rfl
          cases he
          obtain ⟨v, hv, hQ⟩ := hpost _ hq
          cases hv
          exact ⟨_, rfl, hQ⟩
  | lcall_noval ha hp _ hnone ihbody =>
      intro P Q hH hP
      cases hH with
      | lcall h =>
          obtain ⟨vs, proc, ha', hp', hpre, hpost⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, hq⟩ := ihbody _ _ (hΓ _ _ _ hp hpre) rfl
          cases he
          obtain ⟨v, hv, -⟩ := hpost _ hq
          rw [hnone] at hv; cases hv
  | seq_err _ ih₁ =>
      intro P Q hH hP
      cases hH with
      | seq h₁ _ => obtain ⟨e, he, -⟩ := ih₁ _ _ h₁ hP; cases he
  | seq_ret _ ih₁ =>
      intro P Q hH hP
      cases hH with
      | seq h₁ _ =>
          obtain ⟨e, he, hq⟩ := ih₁ _ _ h₁ hP
          cases he; exact ⟨_, rfl, hq⟩
  | seq_ok _ _ ih₁ ih₂ =>
      intro P Q hH hP
      cases hH with
      | seq h₁ h₂ =>
          obtain ⟨e, he, hR⟩ := ih₁ _ _ h₁ hP
          cases he; exact ih₂ _ _ h₂ hR
  | ite_err hb =>
      intro P Q hH hP
      cases hH with
      | ite hg _ _ => obtain ⟨bv, hb'⟩ := hg _ hP; rw [hb] at hb'; cases hb'
  | ite_true hb _ ih =>
      intro P Q hH hP
      cases hH with
      | ite _ h₁ _ => exact ih _ _ h₁ ⟨hP, hb⟩
  | ite_false hb _ ih =>
      intro P Q hH hP
      cases hH with
      | ite _ _ h₂ => exact ih _ _ h₂ ⟨hP, hb⟩
  | while_err hb =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit hg _ _ =>
          obtain ⟨bv, hb'⟩ := hg _ (hinit _ hP); rw [hb] at hb'; cases hb'
  | while_false hb =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit _ _ hexit => exact ⟨_, rfl, hexit _ (hinit _ hP) hb⟩
  | while_true_ok hb _ _ ihbody ihwhile =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit hg hbody hexit =>
          obtain ⟨e, he, hI⟩ := ihbody _ _ hbody ⟨hinit _ hP, hb⟩
          cases he
          exact ihwhile _ _ (.whileDo (fun _ h => h) hg hbody hexit) hI
  | while_true_ret hb _ ihbody =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit _ hbody _ =>
          obtain ⟨e, he, hq⟩ := ihbody _ _ hbody ⟨hinit _ hP, hb⟩
          cases he; exact ⟨_, rfl, hq⟩
  | while_true_err hb _ ihbody =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit _ hbody _ =>
          obtain ⟨e, he, -⟩ := ihbody _ _ hbody ⟨hinit _ hP, hb⟩
          cases he

/-- Soundness: under a valid contract table, a derivable triple is safe
    from every state satisfying its precondition. -/
theorem sound {F : ProcTable} {Γ : Contracts} {P : Assn} {c : Cmd}
    {Q : Exit → Prop} (hΓ : Valid F Γ) (h : HoareP F Γ P c Q) :
    ∀ σ, P σ → Safe F c σ Q :=
  fun _ hP _ ho => sound_step hΓ ho P Q h hP

/-- A valid contract table is semantically valid: every call admitted by
    an entry condition runs the body safely toward its postcondition. -/
theorem contracts_safe {F : ProcTable} {Γ : Contracts} (hΓ : Valid F Γ)
    {p : PName} {i : InitialState} {proc : Proc}
    (hp : F p = some proc) (hpre : (Γ p).pre i) :
    Safe F proc.body (calleeEntry i.1 proc i.2) ((Γ p).post i) :=
  sound hΓ (hΓ p proc i hp hpre) _ rfl

/-! ## Soundness at procedure and program level -/

/-- Partial correctness of mutually recursive procedures from their
    contracts: one derivation per specified body gives `ProcHolds` for
    every specified procedure. -/
theorem procHolds_of_specs {specs : List (PName × Contract)}
    (hbodies : ∀ p s, specOf specs p = some s → ∃ proc, F p = some proc ∧
      ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
        HoareP F (specContracts F specs) (fun σ => σ = calleeEntry i.1 proc i.2)
          proc.body (s.post i)) :
    ∀ p s, specOf specs p = some s → ProcHolds s F p := by
  intro p s hs
  obtain ⟨proc, hp, hbody⟩ := hbodies p s hs
  exact ⟨proc, hp, fun i hlen hpre =>
    sound (specContracts_valid hbodies) (hbody i hlen hpre) _ rfl⟩


theorem holds_of_hoare {prog : Program} {s : Spec} {Γ : Contracts}
    (hΓ : Valid prog.table Γ)
    (hmain : ∃ proc, findProc prog.procs prog.main = some proc ∧
      ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
        HoareP prog.table Γ (fun σ => σ = σ₀) proc.body (s.post σ₀)) :
    Holds s prog := by
  obtain ⟨proc, hp, H⟩ := hmain
  exact ⟨proc, hp, fun σ₀ hentry hpre => sound hΓ (H σ₀ hentry hpre) σ₀ rfl⟩

/-- A program specification from procedure contracts: each specified
    body, and `main`'s body, derived under the contracts of `specs`. -/
theorem holds_of_specs {prog : Program} {s : Spec} {specs : List (PName × Contract)}
    (hbodies : ∀ p ps, specOf specs p = some ps → ∃ proc, prog.table p = some proc ∧
      ∀ i : InitialState, i.2.length = proc.params.length → ps.pre i →
        HoareP prog.table (specContracts prog.table specs)
          (fun σ => σ = calleeEntry i.1 proc i.2) proc.body (ps.post i))
    (hmain : ∃ proc, findProc prog.procs prog.main = some proc ∧
      ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
        HoareP prog.table (specContracts prog.table specs)
          (fun σ => σ = σ₀) proc.body (s.post σ₀)) :
    Holds s prog :=
  holds_of_hoare (specContracts_valid hbodies) hmain

/-! ## Relative completeness -/

/-- Relative completeness: a triple that is safe from every state
    satisfying its precondition is derivable under the exact contracts. -/
theorem complete {F : ProcTable} :
    ∀ (c : Cmd) (P : Assn) (Q : Exit → Prop),
      (∀ σ, P σ → Safe F c σ Q) → HoareP F (ExactContracts F) P c Q := by
  intro c
  induction c with
  | skip =>
      intro P Q hS
      exact .skip fun σ hP => (hS σ hP).post_of .skip
  | lassign x e =>
      intro P Q hS
      refine .lassign fun σ hP => ?_
      cases he : evalExpr e σ with
      | error k => exact ((hS σ hP).no_error (.lassign_err he)).elim
      | ok v => exact ⟨v, rfl, (hS σ hP).post_of (.lassign_ok he)⟩
  | gassign gx e =>
      intro P Q hS
      refine .gassign fun σ hP => ?_
      cases he : evalExpr e σ with
      | error k => exact ((hS σ hP).no_error (.gassign_err he)).elim
      | ok v => exact ⟨v, rfl, (hS σ hP).post_of (.gassign_ok he)⟩
  | store ga idx val =>
      intro P Q hS
      refine .store fun σ hP => ?_
      cases hi : evalExpr idx σ with
      | error k => exact ((hS σ hP).no_error (.store_err_idx hi)).elim
      | ok i =>
          cases hv : evalExpr val σ with
          | error k => exact ((hS σ hP).no_error (.store_err_val hi hv)).elim
          | ok v =>
              by_cases hb : 0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length
              · exact ⟨i, v, rfl, rfl, hb.1, hb.2,
                  (hS σ hP).post_of (.store_ok hi hv hb.1 hb.2)⟩
              · exact ((hS σ hP).no_error (.store_oob hi hv hb)).elim
  | havocL x =>
      intro P Q hS
      exact .havocL fun σ hP v => (hS σ hP).post_of (.havocL v)
  | havocG gx =>
      intro P Q hS
      exact .havocG fun σ hP v => (hS σ hP).post_of (.havocG v)
  | assert b =>
      intro P Q hS
      refine .assert fun σ hP => ?_
      cases hb : evalBExpr b σ with
      | error k => exact ((hS σ hP).no_error (.assert_err hb)).elim
      | ok bv =>
          cases bv with
          | false => exact ((hS σ hP).no_error (.assert_false hb)).elim
          | true => exact ⟨rfl, (hS σ hP).post_of (.assert_ok hb)⟩
  | assume b =>
      intro P Q hS
      refine .assume fun σ hP => ?_
      cases hb : evalBExpr b σ with
      | error k => exact ((hS σ hP).no_error (.assume_err hb)).elim
      | ok bv =>
          refine ⟨bv, rfl, fun ht => ?_⟩
          subst ht
          exact (hS σ hP).post_of (.assume_ok hb)
  | ret =>
      intro P Q hS
      exact .ret fun σ hP => (hS σ hP).post_of .ret
  | retv e =>
      intro P Q hS
      refine .retv fun σ hP => ?_
      cases he : evalExpr e σ with
      | error k => exact ((hS σ hP).no_error (.retv_err he)).elim
      | ok v => exact ⟨v, rfl, (hS σ hP).post_of (.retv_ok he)⟩
  | call p args =>
      intro P Q hS
      refine .call fun σ hP => ?_
      obtain ⟨vs, proc, ha, hp, hpre⟩ := call_facts (hS σ hP) (fun _ => .call_err_args)
        (fun _ => .call_undef) (fun _ _ _ => .call_err_body)
      refine ⟨vs, proc, ha, hp, hpre, fun e ⟨proc', hp', hbody⟩ => ?_⟩
      rw [hp] at hp'; cases hp'
      exact (hS σ hP).post_of (.call_ok ha hp hbody)
  | lcall x p args =>
      intro P Q hS
      refine .lcall fun σ hP => ?_
      obtain ⟨vs, proc, ha, hp, hpre⟩ := call_facts (hS σ hP) (fun _ => .lcall_err_args)
        (fun _ => .lcall_undef) (fun _ _ _ => .lcall_err_body)
      refine ⟨vs, proc, ha, hp, hpre, fun e ⟨proc', hp', hbody⟩ => ?_⟩
      rw [hp] at hp'; cases hp'
      cases e with
      | ok σ' => exact ((hS σ hP).no_error (.lcall_noval ha hp hbody rfl)).elim
      | ret mv σ' =>
          cases mv with
          | none => exact ((hS σ hP).no_error (.lcall_noval ha hp hbody rfl)).elim
          | some v => exact ⟨v, rfl, (hS σ hP).post_of (.lcall_ok ha hp hbody)⟩
  | seq c₁ c₂ ih₁ ih₂ =>
      intro P Q hS
      refine .seq (R := fun σ => Safe F c₂ σ Q) ?_ (ih₂ _ _ fun _ h => h)
      refine ih₁ _ _ fun σ hP o ho => ?_
      cases o with
      | error k => exact ((hS σ hP).no_error (.seq_err ho)).elim
      | ok e =>
          cases e with
          | ok σ' => exact ⟨_, rfl, fun o₂ ho₂ => hS σ hP _ (.seq_ok ho ho₂)⟩
          | ret mv σ' => exact ⟨_, rfl, ((hS σ hP).post_of (.seq_ret ho) : Q _)⟩
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro P Q hS
      refine .ite (fun σ hP => ?_) (ih₁ _ _ fun σ h o ho => hS σ h.1 _ (.ite_true h.2 ho))
        (ih₂ _ _ fun σ h o ho => hS σ h.1 _ (.ite_false h.2 ho))
      cases hb : evalBExpr b σ with
      | error k => exact ((hS σ hP).no_error (.ite_err hb)).elim
      | ok bv => exact ⟨bv, rfl⟩
  | whileDo b c ih =>
      intro P Q hS
      refine .whileDo (I := fun σ => Safe F (.whileDo b c) σ Q) hS ?_ ?_ ?_
      · intro σ hI
        cases hb : evalBExpr b σ with
        | error k => exact (hI.no_error (.while_err hb)).elim
        | ok bv => exact ⟨bv, rfl⟩
      · refine ih _ _ fun σ h o ho => ?_
        cases o with
        | error k => exact (h.1.no_error (.while_true_err h.2 ho)).elim
        | ok e =>
            cases e with
            | ok σ' => exact ⟨_, rfl, fun o' ho' => h.1 _ (.while_true_ok h.2 ho ho')⟩
            | ret mv σ' => exact ⟨_, rfl, (h.1.post_of (.while_true_ret h.2 ho) : Q _)⟩
      · intro σ hI hb
        exact hI.post_of (.while_false hb)

/-- The exact contracts are valid, for every procedure table. -/
theorem exact_valid (F : ProcTable) : Valid F (ExactContracts F) := by
  intro p proc i hp hpre
  refine complete _ _ _ fun σ hσ => ?_
  subst hσ
  exact exact_holds hp hpre

/-- Soundness and completeness together, at the level of one command:
    a triple is safe iff it is derivable under the exact contracts. -/
theorem safe_iff_derivable {F : ProcTable} {P : Assn} {c : Cmd} {Q : Exit → Prop} :
    (∀ σ, P σ → Safe F c σ Q) ↔ HoareP F (ExactContracts F) P c Q :=
  ⟨complete c P Q, sound (exact_valid F)⟩


/-- A program specification is derivable: `main` exists and its body is
    derivable under the exact contracts, from each entry state the
    precondition admits, toward the postcondition. -/
def Derivable (prog : Program) (s : Spec) : Prop :=
  ∃ proc, findProc prog.procs prog.main = some proc ∧
    ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
      HoareP prog.table (ExactContracts prog.table)
        (fun σ => σ = σ₀) proc.body (s.post σ₀)

/-- `Holds` is exactly derivability in the Hoare logic. -/
theorem holds_iff_derivable (s : Spec) (prog : Program) :
    Holds s prog ↔ Derivable prog s := by
  constructor
  · rintro ⟨proc, hp, H⟩
    refine ⟨proc, hp, fun σ₀ hentry hpre => complete _ _ _ fun σ hσ => ?_⟩
    subst hσ
    exact H σ hentry hpre
  · rintro ⟨proc, hp, H⟩
    exact ⟨proc, hp, fun σ₀ hentry hpre =>
      sound (exact_valid _) (H σ₀ hentry hpre) σ₀ rfl⟩

/-! ## The task statement -/

/-- A Hoare proof of a program gives its specification. -/
theorem holds_of_programProvable {s : Spec} {prog : Program} (h : ProgramProvable s prog) :
    Holds s prog := by
  obtain ⟨Γ, hΓ, hmain⟩ := h
  exact holds_of_hoare hΓ hmain

/-- The hoare arm's statement is `Holds`: a program has a Hoare proof
    (some valid contract table, `main`'s body derivable under it) iff its
    specification holds.  No well-formedness hypothesis. -/
theorem programProvable_iff_holds (S : Spec) (P : Program) :
    ProgramProvable S P ↔ Holds S P := by
  refine ⟨holds_of_programProvable, fun h => ?_⟩
  obtain ⟨proc, hp, H⟩ := (holds_iff_derivable S P).1 h
  exact ⟨ExactContracts P.table, exact_valid P.table, proc, hp, H⟩

/-! ## Mixing methods: tables discharged semantically -/

section Mixed

variable {F : ProcTable} {Γ : Contracts}

/-- A discharged contract table: every call an entry condition admits is
    met either by a derivation under `Γ` itself (as in `Valid`;
    recursion allowed) or semantically, by `Safe` (for
    instance from a `ProcHolds` proved by another method, see
    `procHolds_of_specs_lib` below). -/
def Discharged (F : ProcTable) (Γ : Contracts) : Prop :=
  ∀ (p : PName) (proc : Proc) (i : InitialState),
    F p = some proc → (Γ p).pre i →
      HoareP F Γ (fun σ => σ = calleeEntry i.1 proc i.2) proc.body ((Γ p).post i) ∨
      Safe F proc.body (calleeEntry i.1 proc i.2) ((Γ p).post i)

theorem Valid.discharged {F : ProcTable} {Γ : Contracts} (hΓ : Valid F Γ) :
    Discharged F Γ :=
  fun p proc i hp hpre => .inl (hΓ p proc i hp hpre)

/-- A callee's execution, under a discharged table: either the derivation
    and the induction hypothesis, or the semantic discharge. -/
private theorem discharge {F : ProcTable} {Γ : Contracts} (hΓ : Discharged F Γ)
    {p : PName} {i : InitialState} {proc : Proc} {o : Except Fault Exit}
    (hp : F p = some proc) (hpre : (Γ p).pre i)
    (hbody : BigStep F proc.body (calleeEntry i.1 proc i.2) o)
    (ih : ∀ (P : Assn) (Q : Exit → Prop), HoareP F Γ P proc.body Q →
      P (calleeEntry i.1 proc i.2) → ∃ e, o = .ok e ∧ Q e) :
    ∃ e, o = .ok e ∧ (Γ p).post i e := by
  rcases hΓ p proc i hp hpre with hd | hs
  · exact ih _ _ hd rfl
  · exact hs _ hbody

/-- The core of soundness for a discharged table, by induction on the
    execution (the same induction as `sound_step`). -/
theorem sound_step_discharged {F : ProcTable} {Γ : Contracts} (hΓ : Discharged F Γ)
    {c : Cmd} {σ : State} {o : Except Fault Exit} (hstep : BigStep F c σ o) :
    ∀ (P : Assn) (Q : Exit → Prop), HoareP F Γ P c Q → P σ →
      ∃ e, o = .ok e ∧ Q e := by
  induction hstep with
  | skip =>
      intro P Q hH hP
      cases hH with
      | skip h => exact ⟨_, rfl, h _ hP⟩
  | lassign_ok he =>
      intro P Q hH hP
      cases hH with
      | lassign h =>
          obtain ⟨v, he', hQ⟩ := h _ hP
          rw [he] at he'; cases he'; exact ⟨_, rfl, hQ⟩
  | lassign_err he =>
      intro P Q hH hP
      cases hH with
      | lassign h => obtain ⟨v, he', -⟩ := h _ hP; rw [he] at he'; cases he'
  | gassign_ok he =>
      intro P Q hH hP
      cases hH with
      | gassign h =>
          obtain ⟨v, he', hQ⟩ := h _ hP
          rw [he] at he'; cases he'; exact ⟨_, rfl, hQ⟩
  | gassign_err he =>
      intro P Q hH hP
      cases hH with
      | gassign h => obtain ⟨v, he', -⟩ := h _ hP; rw [he] at he'; cases he'
  | store_ok hi hv _ _ =>
      intro P Q hH hP
      cases hH with
      | store h =>
          obtain ⟨i, v, hi', hv', -, -, hQ⟩ := h _ hP
          rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'
          exact ⟨_, rfl, hQ⟩
  | store_oob hi hv hn =>
      intro P Q hH hP
      cases hH with
      | store h =>
          obtain ⟨i, v, hi', hv', h0, hlt, -⟩ := h _ hP
          rw [hi] at hi'; cases hi'
          exact absurd ⟨h0, hlt⟩ hn
  | store_err_idx hi =>
      intro P Q hH hP
      cases hH with
      | store h => obtain ⟨i, v, hi', -⟩ := h _ hP; rw [hi] at hi'; cases hi'
  | store_err_val hi hv =>
      intro P Q hH hP
      cases hH with
      | store h => obtain ⟨i, v, -, hv', -⟩ := h _ hP; rw [hv] at hv'; cases hv'
  | havocL v =>
      intro P Q hH hP
      cases hH with
      | havocL h => exact ⟨_, rfl, h _ hP v⟩
  | havocG v =>
      intro P Q hH hP
      cases hH with
      | havocG h => exact ⟨_, rfl, h _ hP v⟩
  | assert_ok _ =>
      intro P Q hH hP
      cases hH with
      | assert h => exact ⟨_, rfl, (h _ hP).2⟩
  | assert_false hb =>
      intro P Q hH hP
      cases hH with
      | assert h => rw [(h _ hP).1] at hb; cases hb
  | assert_err hb =>
      intro P Q hH hP
      cases hH with
      | assert h => rw [(h _ hP).1] at hb; cases hb
  | assume_ok hb =>
      intro P Q hH hP
      cases hH with
      | assume h =>
          obtain ⟨bv, hb', hQ⟩ := h _ hP
          rw [hb] at hb'; cases hb'; exact ⟨_, rfl, hQ rfl⟩
  | assume_err hb =>
      intro P Q hH hP
      cases hH with
      | assume h => obtain ⟨bv, hb', -⟩ := h _ hP; rw [hb] at hb'; cases hb'
  | ret =>
      intro P Q hH hP
      cases hH with
      | ret h => exact ⟨_, rfl, h _ hP⟩
  | retv_ok he =>
      intro P Q hH hP
      cases hH with
      | retv h =>
          obtain ⟨v, he', hQ⟩ := h _ hP
          rw [he] at he'; cases he'; exact ⟨_, rfl, hQ⟩
  | retv_err he =>
      intro P Q hH hP
      cases hH with
      | retv h => obtain ⟨v, he', -⟩ := h _ hP; rw [he] at he'; cases he'
  | call_err_args ha =>
      intro P Q hH hP
      cases hH with
      | call h => obtain ⟨vs, proc, ha', -⟩ := h _ hP; rw [ha] at ha'; cases ha'
  | call_undef ha hp =>
      intro P Q hH hP
      cases hH with
      | call h => obtain ⟨vs, proc, -, hp', -⟩ := h _ hP; rw [hp] at hp'; cases hp'
  | call_err_body ha hp hbody ihbody =>
      intro P Q hH hP
      cases hH with
      | call h =>
          obtain ⟨vs, proc, ha', hp', hpre, -⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, -⟩ := discharge hΓ hp hpre hbody ihbody
          cases he
  | call_ok ha hp hbody ihbody =>
      intro P Q hH hP
      cases hH with
      | call h =>
          obtain ⟨vs, proc, ha', hp', hpre, hpost⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, hq⟩ := discharge hΓ hp hpre hbody ihbody
          cases he
          exact ⟨_, rfl, hpost _ hq⟩
  | lcall_err_args ha =>
      intro P Q hH hP
      cases hH with
      | lcall h => obtain ⟨vs, proc, ha', -⟩ := h _ hP; rw [ha] at ha'; cases ha'
  | lcall_undef ha hp =>
      intro P Q hH hP
      cases hH with
      | lcall h => obtain ⟨vs, proc, -, hp', -⟩ := h _ hP; rw [hp] at hp'; cases hp'
  | lcall_err_body ha hp hbody ihbody =>
      intro P Q hH hP
      cases hH with
      | lcall h =>
          obtain ⟨vs, proc, ha', hp', hpre, -⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, -⟩ := discharge hΓ hp hpre hbody ihbody
          cases he
  | lcall_ok ha hp hbody ihbody =>
      intro P Q hH hP
      cases hH with
      | lcall h =>
          obtain ⟨vs, proc, ha', hp', hpre, hpost⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, hq⟩ := discharge hΓ hp hpre hbody ihbody
          cases he
          obtain ⟨v, hv, hQ⟩ := hpost _ hq
          cases hv
          exact ⟨_, rfl, hQ⟩
  | lcall_noval ha hp hbody hnone ihbody =>
      intro P Q hH hP
      cases hH with
      | lcall h =>
          obtain ⟨vs, proc, ha', hp', hpre, hpost⟩ := h _ hP
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨e, he, hq⟩ := discharge hΓ hp hpre hbody ihbody
          cases he
          obtain ⟨v, hv, -⟩ := hpost _ hq
          rw [hnone] at hv; cases hv
  | seq_err _ ih₁ =>
      intro P Q hH hP
      cases hH with
      | seq h₁ _ => obtain ⟨e, he, -⟩ := ih₁ _ _ h₁ hP; cases he
  | seq_ret _ ih₁ =>
      intro P Q hH hP
      cases hH with
      | seq h₁ _ =>
          obtain ⟨e, he, hq⟩ := ih₁ _ _ h₁ hP
          cases he; exact ⟨_, rfl, hq⟩
  | seq_ok _ _ ih₁ ih₂ =>
      intro P Q hH hP
      cases hH with
      | seq h₁ h₂ =>
          obtain ⟨e, he, hR⟩ := ih₁ _ _ h₁ hP
          cases he; exact ih₂ _ _ h₂ hR
  | ite_err hb =>
      intro P Q hH hP
      cases hH with
      | ite hg _ _ => obtain ⟨bv, hb'⟩ := hg _ hP; rw [hb] at hb'; cases hb'
  | ite_true hb _ ih =>
      intro P Q hH hP
      cases hH with
      | ite _ h₁ _ => exact ih _ _ h₁ ⟨hP, hb⟩
  | ite_false hb _ ih =>
      intro P Q hH hP
      cases hH with
      | ite _ _ h₂ => exact ih _ _ h₂ ⟨hP, hb⟩
  | while_err hb =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit hg _ _ =>
          obtain ⟨bv, hb'⟩ := hg _ (hinit _ hP); rw [hb] at hb'; cases hb'
  | while_false hb =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit _ _ hexit => exact ⟨_, rfl, hexit _ (hinit _ hP) hb⟩
  | while_true_ok hb _ _ ihbody ihwhile =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit hg hbody hexit =>
          obtain ⟨e, he, hI⟩ := ihbody _ _ hbody ⟨hinit _ hP, hb⟩
          cases he
          exact ihwhile _ _ (.whileDo (fun _ h => h) hg hbody hexit) hI
  | while_true_ret hb _ ihbody =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit _ hbody _ =>
          obtain ⟨e, he, hq⟩ := ihbody _ _ hbody ⟨hinit _ hP, hb⟩
          cases he; exact ⟨_, rfl, hq⟩
  | while_true_err hb _ ihbody =>
      intro P Q hH hP
      cases hH with
      | whileDo hinit _ hbody _ =>
          obtain ⟨e, he, -⟩ := ihbody _ _ hbody ⟨hinit _ hP, hb⟩
          cases he

/-- Soundness under a table whose entries are discharged by derivations
    or semantically (`Discharged`). -/
theorem sound_discharged {F : ProcTable} {Γ : Contracts} {P : Assn} {c : Cmd}
    {Q : Exit → Prop} (hΓ : Discharged F Γ) (h : HoareP F Γ P c Q) :
    ∀ σ, P σ → Safe F c σ Q :=
  fun _ hP _ ho => sound_step_discharged hΓ ho P Q h hP

/-- The same for a discharged table. -/
theorem contracts_safe_discharged {F : ProcTable} {Γ : Contracts} (hΓ : Discharged F Γ)
    {p : PName} {i : InitialState} {proc : Proc}
    (hp : F p = some proc) (hpre : (Γ p).pre i) :
    Safe F proc.body (calleeEntry i.1 proc i.2) ((Γ p).post i) := by
  rcases hΓ p proc i hp hpre with hd | hs
  · exact sound_discharged hΓ hd _ rfl
  · exact hs


/-! ## Tables `lib ++ specs` -/

/-- The contract table of `lib ++ specs` is discharged when every
    contract of `lib` is already known to hold (`ProcHolds`, proved by any
    method), and every body specified in `specs` is derivable, under the
    whole table, from each admitted entry state.  Bodies in `specs` may
    call each other and themselves; unspecified procedures cannot be
    called. -/
theorem specContracts_valid_lib {lib specs : List (PName × Contract)}
    (hlib : ∀ p s, specOf lib p = some s → ProcHolds s F p)
    (hbodies : ∀ p s, specOf specs p = some s → ∃ proc, F p = some proc ∧
      ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
        HoareP F (specContracts F (lib ++ specs)) (fun σ => σ = calleeEntry i.1 proc i.2)
          proc.body (s.post i)) :
    Discharged F (specContracts F (lib ++ specs)) := by
  intro p proc i hp hpre
  cases hl : specOf lib p with
  | some s =>
      refine .inr (specContracts_holds hp hpre fun s' hs' => ?_)
      rw [specOf_append, hl] at hs'; cases hs'
      exact hlib p s hl
  | none =>
      cases hsp : specOf specs p with
      | some s =>
          have hs : specOf (lib ++ specs) p = some s := by rw [specOf_append, hl, hsp]
          rw [specContracts_of hs] at hpre ⊢
          obtain ⟨proc', hp', hbody⟩ := hbodies p s hsp
          rw [hp] at hp'; cases hp'
          exact .inl (hbody i (hpre.1 proc hp) hpre.2)
      | none =>
          refine .inr (specContracts_holds hp hpre fun s' hs' => ?_)
          rw [specOf_append, hl, hsp] at hs'; cases hs'

/-- Partial correctness of mutually recursive procedures, next to
    contracts proved by other methods: given `ProcHolds` for every
    contract of `lib`, one derivation per body specified in `specs`,
    under the contracts of `lib ++ specs`, gives `ProcHolds` for every
    contract of `specs`. -/
theorem procHolds_of_specs_lib {lib specs : List (PName × Contract)}
    (hlib : ∀ p s, specOf lib p = some s → ProcHolds s F p)
    (hbodies : ∀ p s, specOf specs p = some s → ∃ proc, F p = some proc ∧
      ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
        HoareP F (specContracts F (lib ++ specs)) (fun σ => σ = calleeEntry i.1 proc i.2)
          proc.body (s.post i)) :
    ∀ p s, specOf specs p = some s → ProcHolds s F p := by
  intro p s hs
  obtain ⟨proc, hp, hbody⟩ := hbodies p s hs
  exact ⟨proc, hp, fun i hlen hpre =>
    sound_discharged (specContracts_valid_lib hlib hbodies) (hbody i hlen hpre) _ rfl⟩

/-! ## Calls of procedures under their exact contract -/

/-- A void call of a procedure under its exact contract (in
    `specContractsExact`: any unlisted procedure, see `specContractsExact_none`).
    The premise is the safety of the callee's body toward the caller's
    postcondition, obtained by any method: `sound`/`sound_discharged` on a
    derivation of the body under another valid table (for instance one
    of lower-level procedures), or directly on the semantics.  A
    procedure on a recursion cycle with the procedure being proved needs
    a contract instead. -/
theorem call_exact {p : PName} {args : List Expr} {P : Assn} {Q : Exit → Prop}
    (hΓ : Γ p = ExactContracts F p)
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      Safe F proc.body (calleeEntry σ.glob proc vs) (fun e => Q (.ok (afterCall σ e)))) :
    HoareP F Γ P (.call p args) Q := by
  refine .call fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hS⟩ := h σ hσ
  rw [hΓ]
  exact ⟨vs, proc, ha, hp, exact_of_safe hp hS⟩

/-- `x := p(…)` under the exact contract of `p` (see `call_exact`). -/
theorem lcall_exact {x : Var} {p : PName} {args : List Expr} {P : Assn} {Q : Exit → Prop}
    (hΓ : Γ p = ExactContracts F p)
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      Safe F proc.body (calleeEntry σ.glob proc vs)
        (fun e => ∃ v, e.retVal = some v ∧ Q (.ok (afterLCall σ x v e)))) :
    HoareP F Γ P (.lcall x p args) Q := by
  refine .lcall fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hS⟩ := h σ hσ
  rw [hΓ]
  exact ⟨vs, proc, ha, hp, exact_of_safe hp hS⟩

/-! ## Program level -/

/-- A program specification holds when `main` exists and its body is
    derivable, under a discharged contract table, from each entry
    state the precondition admits. -/
theorem holds_of_hoare_discharged {prog : Program} {s : Spec} {Γ : Contracts}
    (hΓ : Discharged prog.table Γ)
    (hmain : ∃ proc, findProc prog.procs prog.main = some proc ∧
      ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
        HoareP prog.table Γ (fun σ => σ = σ₀) proc.body (s.post σ₀)) :
    Holds s prog := by
  obtain ⟨proc, hp, H⟩ := hmain
  exact ⟨proc, hp, fun σ₀ hentry hpre => sound_discharged hΓ (H σ₀ hentry hpre) σ₀ rfl⟩

/-- A program specification from procedure contracts, next to contracts
    proved by other methods: `ProcHolds` for every contract of `lib`, and
    each body specified in `specs`, and `main`'s body, derived under the
    contracts of `lib ++ specs`. -/
theorem holds_of_specs_lib {prog : Program} {s : Spec} {lib specs : List (PName × Contract)}
    (hlib : ∀ p ps, specOf lib p = some ps → ProcHolds ps prog.table p)
    (hbodies : ∀ p ps, specOf specs p = some ps → ∃ proc, prog.table p = some proc ∧
      ∀ i : InitialState, i.2.length = proc.params.length → ps.pre i →
        HoareP prog.table (specContracts prog.table (lib ++ specs))
          (fun σ => σ = calleeEntry i.1 proc i.2) proc.body (ps.post i))
    (hmain : ∃ proc, findProc prog.procs prog.main = some proc ∧
      ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
        HoareP prog.table (specContracts prog.table (lib ++ specs))
          (fun σ => σ = σ₀) proc.body (s.post σ₀)) :
    Holds s prog :=
  holds_of_hoare_discharged (specContracts_valid_lib hlib hbodies) hmain


end Mixed

end LHL.Hoare
