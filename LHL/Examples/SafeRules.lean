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
  Small rules for `Safe`, proved directly on `BigStep` (untrusted).

  They only exist to keep the example proofs short: each one inverts the
  big-step rules of one command.  They are not a program logic (no
  completeness, no procedure contracts beyond `ProcHolds`); Phase 2
  builds the real ones.
-/

import LHL.Core

namespace LHL.Examples

variable {F : ProcTable} {σ : State} {Q : Exit → Prop}

theorem safe_conseq {c : Cmd} {Q' : Exit → Prop} (h : Safe F c σ Q)
    (hq : ∀ e, Q e → Q' e) : Safe F c σ Q' := by
  intro o ho
  obtain ⟨e, rfl, he⟩ := h o ho
  exact ⟨e, rfl, hq e he⟩

theorem safe_skip (h : Q (.ok σ)) : Safe F .skip σ Q := by
  intro o ho
  cases ho
  exact ⟨_, rfl, h⟩

theorem safe_lassign {x : Var} {e : Expr} {v : Int} (he : evalExpr e σ = .ok v)
    (h : Q (.ok (σ.updLocal x v))) : Safe F (.lassign x e) σ Q := by
  intro o ho
  cases ho with
  | lassign_ok he' => rw [he] at he'; cases he'; exact ⟨_, rfl, h⟩
  | lassign_err he' => rw [he] at he'; cases he'

theorem safe_gassign {gx : GVar} {e : Expr} {v : Int} (he : evalExpr e σ = .ok v)
    (h : Q (.ok (σ.updGVar gx v))) : Safe F (.gassign gx e) σ Q := by
  intro o ho
  cases ho with
  | gassign_ok he' => rw [he] at he'; cases he'; exact ⟨_, rfl, h⟩
  | gassign_err he' => rw [he] at he'; cases he'

theorem safe_store {ga : GAVar} {idx val : Expr} {i v : Int}
    (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v)
    (h0 : 0 ≤ i) (hlt : i.toNat < (σ.glob.arrs ga).length)
    (h : Q (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)))) :
    Safe F (.store ga idx val) σ Q := by
  intro o ho
  cases ho with
  | store_ok hi' hv' _ _ =>
      rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'; exact ⟨_, rfl, h⟩
  | store_oob hi' hv' hn =>
      rw [hi] at hi'; cases hi'; exact absurd ⟨h0, hlt⟩ hn
  | store_err_idx hi' => rw [hi] at hi'; cases hi'
  | store_err_val hi' hv' => rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'

theorem safe_havocL {x : Var} (h : ∀ v, Q (.ok (σ.updLocal x v))) :
    Safe F (.havocL x) σ Q := by
  intro o ho
  cases ho with
  | havocL v => exact ⟨_, rfl, h v⟩

theorem safe_havocG {gx : GVar} (h : ∀ v, Q (.ok (σ.updGVar gx v))) :
    Safe F (.havocG gx) σ Q := by
  intro o ho
  cases ho with
  | havocG v => exact ⟨_, rfl, h v⟩

theorem safe_assert {b : BExpr} (hb : evalBExpr b σ = .ok true) (h : Q (.ok σ)) :
    Safe F (.assert b) σ Q := by
  intro o ho
  cases ho with
  | assert_ok _ => exact ⟨_, rfl, h⟩
  | assert_false hb' => rw [hb] at hb'; cases hb'
  | assert_err hb' => rw [hb] at hb'; cases hb'

theorem safe_assume {b : BExpr} {bv : Bool} (hb : evalBExpr b σ = .ok bv)
    (h : bv = true → Q (.ok σ)) : Safe F (.assume b) σ Q := by
  intro o ho
  cases ho with
  | assume_ok hb' => rw [hb] at hb'; cases hb'; exact ⟨_, rfl, h rfl⟩
  | assume_err hb' => rw [hb] at hb'; cases hb'

theorem safe_ret (h : Q (.ret none σ)) : Safe F .ret σ Q := by
  intro o ho
  cases ho
  exact ⟨_, rfl, h⟩

theorem safe_retv {e : Expr} {v : Int} (he : evalExpr e σ = .ok v)
    (h : Q (.ret (some v) σ)) : Safe F (.retv e) σ Q := by
  intro o ho
  cases ho with
  | retv_ok he' => rw [he] at he'; cases he'; exact ⟨_, rfl, h⟩
  | retv_err he' => rw [he] at he'; cases he'

/-- What `c₁` must ensure for `c₁ ; c₂`: a fall-through continues safely
    with `c₂`, a return satisfies `Q` at once. -/
def SeqPost (F : ProcTable) (c₂ : Cmd) (Q : Exit → Prop) : Exit → Prop
  | .ok σ' => Safe F c₂ σ' Q
  | .ret mv σ' => Q (.ret mv σ')

theorem safe_seq {c₁ c₂ : Cmd} (h : Safe F c₁ σ (SeqPost F c₂ Q)) :
    Safe F (.seq c₁ c₂) σ Q := by
  intro o ho
  cases ho with
  | seq_err h₁ => obtain ⟨_, he, _⟩ := h _ h₁; cases he
  | seq_ret h₁ =>
      obtain ⟨_, he, hq⟩ := h _ h₁; cases he; exact ⟨_, rfl, hq⟩
  | seq_ok h₁ h₂ =>
      obtain ⟨_, he, hq⟩ := h _ h₁; cases he; exact hq _ h₂

theorem safe_ite {b : BExpr} {c₁ c₂ : Cmd} {bv : Bool} (hb : evalBExpr b σ = .ok bv)
    (h : Safe F (if bv then c₁ else c₂) σ Q) : Safe F (.ite b c₁ c₂) σ Q := by
  intro o ho
  cases ho with
  | ite_err hb' => rw [hb] at hb'; cases hb'
  | ite_true hb' h₁ => rw [hb] at hb'; cases hb'; exact h _ h₁
  | ite_false hb' h₂ => rw [hb] at hb'; cases hb'; exact h _ h₂

/-- What the loop body must ensure: a fall-through restores the
    invariant, a return satisfies `Q`. -/
def LoopPost (I : State → Prop) (Q : Exit → Prop) : Exit → Prop
  | .ok σ' => I σ'
  | .ret mv σ' => Q (.ret mv σ')

/-- The invariant rule, by induction on the loop's derivation. -/
theorem safe_while {b : BExpr} {c : Cmd} (I : State → Prop) (h0 : I σ)
    (step : ∀ σ, I σ → ∃ bv, evalBExpr b σ = .ok bv ∧
      (bv = true → Safe F c σ (LoopPost I Q)) ∧ (bv = false → Q (.ok σ))) :
    Safe F (.whileDo b c) σ Q := by
  intro o ho
  generalize hw : Cmd.whileDo b c = w at ho
  revert h0 hw
  induction ho with
  | while_err hb =>
      intro h0 hw
      cases hw
      obtain ⟨bv, hb', _, _⟩ := step _ h0
      rw [hb] at hb'; cases hb'
  | while_false hb =>
      intro h0 hw
      cases hw
      obtain ⟨bv, hb', _, hf⟩ := step _ h0
      rw [hb] at hb'; cases hb'; exact ⟨_, rfl, hf rfl⟩
  | while_true_ok hb hc _ _ ih =>
      intro h0 hw
      cases hw
      obtain ⟨bv, hb', ht, _⟩ := step _ h0
      rw [hb] at hb'; cases hb'
      obtain ⟨_, he, hI⟩ := ht rfl _ hc
      cases he
      exact ih hI rfl
  | while_true_ret hb hc =>
      intro h0 hw
      cases hw
      obtain ⟨bv, hb', ht, _⟩ := step _ h0
      rw [hb] at hb'; cases hb'
      obtain ⟨_, he, hq⟩ := ht rfl _ hc
      cases he
      exact ⟨_, rfl, hq⟩
  | while_true_err hb hc =>
      intro h0 hw
      cases hw
      obtain ⟨bv, hb', ht, _⟩ := step _ h0
      rw [hb] at hb'; cases hb'
      obtain ⟨_, he, _⟩ := ht rfl _ hc
      cases he
  | _ => intro _ hw; cases hw

theorem safe_call {p : PName} {args : List Expr} {vs : List Int} {proc : Proc}
    (ha : evalArgs args σ = .ok vs) (hp : F p = some proc)
    (h : Safe F proc.body (calleeEntry σ.glob proc vs)
      (fun e => Q (.ok { glob := e.state.glob, loc := σ.loc }))) :
    Safe F (.call p args) σ Q := by
  intro o ho
  cases ho with
  | call_err_args ha' => rw [ha] at ha'; cases ha'
  | call_undef _ hp' => rw [hp] at hp'; cases hp'
  | call_err_body ha' hp' hb =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
      obtain ⟨_, he, _⟩ := h _ hb; cases he
  | call_ok ha' hp' hb =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
      obtain ⟨_, he, hq⟩ := h _ hb; cases he; exact ⟨_, rfl, hq⟩

theorem safe_lcall {x : Var} {p : PName} {args : List Expr} {vs : List Int}
    {proc : Proc} (ha : evalArgs args σ = .ok vs) (hp : F p = some proc)
    (h : Safe F proc.body (calleeEntry σ.glob proc vs)
      (fun e => ∃ v, e.retVal = some v ∧
        Q (.ok { glob := e.state.glob, loc := upd σ.loc x v }))) :
    Safe F (.lcall x p args) σ Q := by
  intro o ho
  cases ho with
  | lcall_err_args ha' => rw [ha] at ha'; cases ha'
  | lcall_undef _ hp' => rw [hp] at hp'; cases hp'
  | lcall_err_body ha' hp' hb =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
      obtain ⟨_, he, _⟩ := h _ hb; cases he
  | lcall_ok ha' hp' hb =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
      obtain ⟨_, he, v, hv, hq⟩ := h _ hb
      cases he; cases hv; exact ⟨_, rfl, hq⟩
  | lcall_noval ha' hp' hb hnone =>
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
      obtain ⟨_, he, v, hv, _⟩ := h _ hb
      cases he; rw [hnone] at hv; cases hv

/-- A call through a proved contract: the callee's body is not looked at. -/
theorem safe_lcall_spec {x : Var} {p : PName} {args : List Expr} {vs : List Int}
    {s : Contract} (hs : ProcHolds s F p) (ha : evalArgs args σ = .ok vs)
    (hlen : ∀ proc, F p = some proc → vs.length = proc.params.length)
    (hpre : s.pre (σ.glob, vs))
    (h : ∀ e, s.post (σ.glob, vs) e → ∃ v, e.retVal = some v ∧
      Q (.ok { glob := e.state.glob, loc := upd σ.loc x v })) :
    Safe F (.lcall x p args) σ Q := by
  obtain ⟨proc, hp, hbody⟩ := hs
  exact safe_lcall ha hp (safe_conseq (hbody (σ.glob, vs) (hlen proc hp) hpre) h)

/-- A void call through a proved contract. -/
theorem safe_call_spec {p : PName} {args : List Expr} {vs : List Int}
    {s : Contract} (hs : ProcHolds s F p) (ha : evalArgs args σ = .ok vs)
    (hlen : ∀ proc, F p = some proc → vs.length = proc.params.length)
    (hpre : s.pre (σ.glob, vs))
    (h : ∀ e, s.post (σ.glob, vs) e → Q (.ok { glob := e.state.glob, loc := σ.loc })) :
    Safe F (.call p args) σ Q := by
  obtain ⟨proc, hp, hbody⟩ := hs
  exact safe_call ha hp (safe_conseq (hbody (σ.glob, vs) (hlen proc hp) hpre) h)

end LHL.Examples
