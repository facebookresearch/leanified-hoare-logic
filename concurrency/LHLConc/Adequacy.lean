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
  Adequacy: on sequential code, the interleaving semantics has exactly
  the outcomes of `BigStep`.

  `LHLConc/Semantics.lean` is new trusted code, and its rules restate
  `BigStep` one basic command at a time on the embedding `c.toC` of a
  sequential command: assignments, stores, `havoc`, guards, loops
  unfolded through `seq`, calls entered and left through a `frame` (the
  body running as `proc.body.toC`), `ret`/`retv` skipping to the
  enclosing frame, faults.  `bigStep_iff_ends` checks the restatement
  against `BigStep` for every `Cmd` and every procedure table, so a slip
  in a frame, a return value or a fault would show here.
  `csafe_cmd_iff` then says that a thread running a sequential command
  `c.toC` is `CSafe` exactly when `c` is `Safe`.

  Both directions go through runtime terms.  From `BigStep` to steps, by
  induction on the derivation (`ends_of_bigStep`).  Back, through `RBig`,
  the big-step meaning of a sequential runtime term: each step preserves
  it backwards (`rbig_of_step`), so it follows a whole execution to its
  start.  `Rt.IsSeq` -- no `par`, no atomic block, no `await`, every
  command still to run in the image of `Cmd.toC` (`CCmd.IsSeq`) -- is
  the fragment the embedding never leaves; `CCmd.toCmd` reads a command
  of that image back as the `Cmd` it embeds.

  Ported from Leanified's `LeanifiedHL/Lang/Conc/Adequacy.lean`.
-/
import LHLConc.Lemmas

namespace LHL.Conc

open LHL

variable {F : ProcTable}

/-! ## From `BigStep` to steps -/

/-- A `BigStep` outcome as steps: steps to `skip` (fallen off the end),
    to `ret mv` (returned), or to a term that faults. -/
def Ends (F : ProcTable) (r : Rt) (σ : State) : Except Fault Exit → Prop
  | .ok (.ok σ') => Steps F r σ (.src (.basic .skip)) σ'
  | .ok (.ret mv σ') => Steps F r σ (.ret mv) σ'
  | .error k => ∃ r' σ', Steps F r σ r' σ' ∧ CStep F r' σ' (.fault k)

theorem Ends.of_steps {r σ r' σ' o} (h₁ : Steps F r σ r' σ') (h₂ : Ends F r' σ' o) :
    Ends F r σ o := by
  match o, h₂ with
  | .ok (.ok _), h₂ => exact h₁.trans h₂
  | .ok (.ret _ _), h₂ => exact h₁.trans h₂
  | .error _, ⟨r'', σ'', hs, he⟩ => exact ⟨r'', σ'', h₁.trans hs, he⟩

theorem Ends.fault {r σ k} (h : CStep F r σ (.fault k)) : Ends F r σ (.error k) :=
  ⟨r, σ, .refl, h⟩

/-- A sequence: the first part's fault or return is the sequence's. -/
theorem Ends.seq_err {r σ c k} (h : Ends F r σ (.error k)) : Ends F (.seq r c) σ (.error k) := by
  obtain ⟨_, _, hs, he⟩ := h
  exact ⟨_, _, Steps.seq c hs, he.seq_fault⟩

theorem Ends.seq_ret {r σ c mv σ'} (h : Ends F r σ (.ok (.ret mv σ'))) :
    Ends F (.seq r c) σ (.ok (.ret mv σ')) :=
  (Steps.seq c h).trans (.single .seqRet)

theorem Ends.frame_err {r σ dst ℓ k} (h : Ends F r σ (.error k)) :
    Ends F (.frame dst ℓ r) σ (.error k) := by
  obtain ⟨_, _, hs, he⟩ := h
  exact ⟨_, _, Steps.frame dst ℓ hs, he.frame_fault⟩

theorem ends_of_bigStep {c σ o} (h : BigStep F c σ o) : Ends F (.src c.toC) σ o := by
  induction h with
  | skip => exact .refl
  | lassign_ok hv => exact .single (.lassign_ok hv)
  | lassign_err hk => exact .fault (.lassign_err hk)
  | gassign_ok hv => exact .single (.gassign_ok hv)
  | gassign_err hk => exact .fault (.gassign_err hk)
  | store_ok hi hv h0 hl => exact .single (.store_ok hi hv h0 hl)
  | store_oob hi hv hn => exact .fault (.store_oob hi hv hn)
  | store_err_idx hk => exact .fault (.store_err_idx hk)
  | store_err_val hi hk => exact .fault (.store_err_val hi hk)
  | havocL v => exact .single (.havocL v)
  | havocG v => exact .single (.havocG v)
  | assert_ok hb => exact .single (.assert_ok hb)
  | assert_false hb => exact .fault (.assert_false hb)
  | assert_err hk => exact .fault (.assert_err hk)
  | assume_ok hb => exact .single (.assume_ok hb)
  | assume_err hk => exact .fault (.assume_err hk)
  | ret => exact .single .ret
  | retv_ok hv => exact .single (.retv_ok hv)
  | retv_err hk => exact .fault (.retv_err hk)
  | call_err_args hk => exact .fault (.call_err_args hk)
  | call_undef ha hp => exact .fault (.call_undef ha hp)
  | call_err_body ha hp _ ih => exact Ends.of_steps (.single (.call ha hp)) ih.frame_err
  | @call_ok p args σ vs proc e ha hp _ ih =>
      show Steps _ _ _ _ _
      refine (Steps.single (.call ha hp)).trans ?_
      cases e with
      | ok σ' => exact (Steps.frame none σ.loc ih).trans (.single .frameDone)
      | ret mv σ' => exact (Steps.frame none σ.loc ih).trans (.single .frameRet)
  | lcall_err_args hk => exact .fault (.lcall_err_args hk)
  | lcall_undef ha hp => exact .fault (.lcall_undef ha hp)
  | lcall_err_body ha hp _ ih => exact Ends.of_steps (.single (.lcall ha hp)) ih.frame_err
  | @lcall_ok x p args σ vs proc σ' v ha hp _ ih =>
      show Steps _ _ _ _ _
      exact (Steps.single (.lcall ha hp)).trans
        ((Steps.frame (some x) σ.loc ih).trans (.single .frameRet))
  | @lcall_noval x p args σ vs proc e ha hp _ hv ih =>
      refine Ends.of_steps (.single (.lcall ha hp)) ?_
      cases e with
      | ok σ' => exact ⟨_, _, Steps.frame (some x) σ.loc ih, .frameDone⟩
      | ret mv σ' =>
          cases hv
          exact ⟨_, _, Steps.frame (some x) σ.loc ih, .frameRet⟩
  | seq_err _ ih => exact Ends.of_steps (.single .seq) ih.seq_err
  | seq_ret _ ih => exact Ends.of_steps (.single .seq) ih.seq_ret
  | seq_ok _ _ ih₁ ih₂ =>
      exact Ends.of_steps ((Steps.single .seq).trans ((Steps.seq _ ih₁).trans (.single .seqDone)))
        ih₂
  | ite_err hk => exact .fault (.ite_err hk)
  | ite_true hb _ ih => exact Ends.of_steps (.single (.ite_true hb)) ih
  | ite_false hb _ ih => exact Ends.of_steps (.single (.ite_false hb)) ih
  | while_err hk => exact .fault (.while_err hk)
  | while_false hb => exact .single (.while_false hb)
  | while_true_ok hb _ _ ih₁ ih₂ =>
      exact Ends.of_steps
        ((Steps.single (.while_true hb)).trans ((Steps.seq _ ih₁).trans (.single .seqDone))) ih₂
  | while_true_ret hb _ ih => exact Ends.of_steps (.single (.while_true hb)) ih.seq_ret
  | while_true_err hb _ ih => exact Ends.of_steps (.single (.while_true hb)) ih.seq_err

/-! ## The sequential fragment -/

/-- The image of `Cmd.toC`: basic commands, sequences, conditionals and
    loops; no `par`, atomic block or `await`. -/
inductive CCmd.IsSeq : CCmd → Prop where
  | basic {b} : CCmd.IsSeq (.basic b)
  | seq {c₁ c₂} : CCmd.IsSeq c₁ → CCmd.IsSeq c₂ → CCmd.IsSeq (.seq c₁ c₂)
  | ite {b c₁ c₂} : CCmd.IsSeq c₁ → CCmd.IsSeq c₂ → CCmd.IsSeq (.ite b c₁ c₂)
  | whileDo {b c} : CCmd.IsSeq c → CCmd.IsSeq (.whileDo b c)

/-- A command of the image of `Cmd.toC` read back as the `Cmd` it embeds
    (`Cmd.toCmd_toC`).  On `par`, atomic blocks and `await`, outside the
    image, the value is `skip` and means nothing: `Rt.IsSeq` excludes
    them. -/
def CCmd.toCmd : CCmd → Cmd
  | .basic b => b.toCmd
  | .seq c₁ c₂ => .seq c₁.toCmd c₂.toCmd
  | .ite b c₁ c₂ => .ite b c₁.toCmd c₂.toCmd
  | .whileDo b c => .whileDo b c.toCmd
  | .par _ _ | .atomic _ | .await _ _ => .skip

theorem _root_.LHL.Cmd.isSeq_toC (c : Cmd) : c.toC.IsSeq := by
  induction c with
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ite _ _ _ ih₁ ih₂ => exact .ite ih₁ ih₂
  | whileDo _ _ ih => exact .whileDo ih
  | _ => exact .basic

@[simp] theorem _root_.LHL.Cmd.toCmd_toC (c : Cmd) : c.toC.toCmd = c := by
  induction c with
  | seq _ _ ih₁ ih₂ => simp only [Cmd.toC, CCmd.toCmd, ih₁, ih₂]
  | ite _ _ _ ih₁ ih₂ => simp only [Cmd.toC, CCmd.toCmd, ih₁, ih₂]
  | whileDo _ _ ih => simp only [Cmd.toC, CCmd.toCmd, ih]
  | _ => rfl

/-! ## From steps back to `BigStep` -/

/-- Runtime terms the embedding of a `Cmd` reaches: no `par`, no atomic
    block or `await`, and every command still to run in the image of
    `Cmd.toC`. -/
inductive Rt.IsSeq : Rt → Prop where
  | src {c} : c.IsSeq → Rt.IsSeq (.src c)
  | ret {mv} : Rt.IsSeq (.ret mv)
  | seq {r c} : Rt.IsSeq r → c.IsSeq → Rt.IsSeq (.seq r c)
  | frame {dst ℓ r} : Rt.IsSeq r → Rt.IsSeq (.frame dst ℓ r)

theorem Rt.IsSeq.src_inv {c} (h : Rt.IsSeq (.src c)) : c.IsSeq := by
  cases h; assumption

/-- The big-step meaning of a sequential runtime term: run what is
    running, then the continuation, each command read back by
    `CCmd.toCmd`; a `frame` ends as a call does. -/
inductive RBig (F : ProcTable) : Rt → State → Except Fault Exit → Prop where
  | src {c σ o} : BigStep F c.toCmd σ o → RBig F (.src c) σ o
  | ret {mv σ} : RBig F (.ret mv) σ (.ok (.ret mv σ))
  | seq {r c σ σ' o} :
      RBig F r σ (.ok (.ok σ')) → BigStep F c.toCmd σ' o → RBig F (.seq r c) σ o
  | seqErr {r c σ k} : RBig F r σ (.error k) → RBig F (.seq r c) σ (.error k)
  | seqRet {r c σ mv σ'} :
      RBig F r σ (.ok (.ret mv σ')) → RBig F (.seq r c) σ (.ok (.ret mv σ'))
  | frameNone {r ℓ σ e} :
      RBig F r σ (.ok e) →
      RBig F (.frame none ℓ r) σ (.ok (.ok { glob := e.state.glob, loc := ℓ }))
  | frameSome {r x ℓ σ v σ'} :
      RBig F r σ (.ok (.ret (some v) σ')) →
      RBig F (.frame (some x) ℓ r) σ (.ok (.ok { glob := σ'.glob, loc := upd ℓ x v }))
  | frameNoval {r x ℓ σ e} :
      RBig F r σ (.ok e) → e.retVal = none →
      RBig F (.frame (some x) ℓ r) σ (.error .noReturnValue)
  | frameErr {r dst ℓ σ k} : RBig F r σ (.error k) → RBig F (.frame dst ℓ r) σ (.error k)

theorem RBig.src_inv {c σ o} (h : RBig F (.src c) σ o) : BigStep F c.toCmd σ o := by
  cases h; assumption

theorem RBig.src_inv_toC {c : Cmd} {σ o} (h : RBig F (.src c.toC) σ o) : BigStep F c σ o := by
  have h := h.src_inv
  rwa [Cmd.toCmd_toC] at h

theorem RBig.skip_inv {σ o} (h : RBig F (.src (.basic .skip)) σ o) : o = .ok (.ok σ) := by
  have h : BigStep F .skip σ o := h.src_inv
  cases h; rfl

theorem RBig.ret_inv {mv σ o} (h : RBig F (.ret mv) σ o) : o = .ok (.ret mv σ) := by
  cases h; rfl

/-- `returnTo`'s result, as the end of a frame in `RBig`. -/
theorem rbig_frame_returnTo {dst ℓ r σ e r' σ' o}
    (he : RBig F r σ (.ok e))
    (hres : returnTo dst ℓ e.state.glob e.retVal = .next r' σ')
    (ho : RBig F r' σ' o) : RBig F (.frame dst ℓ r) σ o := by
  cases dst with
  | none =>
      cases hres
      rw [RBig.skip_inv ho]
      exact .frameNone he
  | some x =>
      cases e with
      | ok τ => cases hres
      | ret mv τ =>
          cases mv with
          | none => cases hres
          | some v =>
              cases hres
              rw [RBig.skip_inv ho]
              exact .frameSome he

theorem rbig_frame_returnTo_fault {dst ℓ r σ e k}
    (he : RBig F r σ (.ok e))
    (hres : returnTo dst ℓ e.state.glob e.retVal = .fault k) :
    RBig F (.frame dst ℓ r) σ (.error k) := by
  cases dst with
  | none => cases hres
  | some x =>
      cases e with
      | ok τ => cases hres; exact .frameNoval he rfl
      | ret mv τ =>
          cases mv with
          | none => cases hres; exact .frameNoval he rfl
          | some v => cases hres

/-- A step keeps a term sequential. -/
theorem Rt.IsSeq.step {r σ res} (hs : Rt.IsSeq r) (h : CStep F r σ res) :
    ∀ {r' σ'}, res = .next r' σ' → Rt.IsSeq r' := by
  induction h with
  | seqStep _ ih =>
      intro r' σ' he
      obtain ⟨r₀, rfl, rfl⟩ := StepRes.mapRt_eq_next he
      cases hs with | seq hs hc => exact .seq (ih hs rfl) hc
  | frameStep _ ih =>
      intro r' σ' he
      obtain ⟨r₀, rfl, rfl⟩ := StepRes.mapRt_eq_next he
      cases hs with | frame hs => exact .frame (ih hs rfl)
  | seqDone => intro r' σ' he; cases he; cases hs with | seq _ hc => exact .src hc
  | seqRet => intro r' σ' he; cases he; exact .ret
  | frameDone =>
      intro r' σ' he
      rename_i dst _ _
      cases dst <;> simp only [returnTo] at he <;>
        first | (cases he; done) | (cases he; exact .src .basic)
  | frameRet =>
      intro r' σ' he
      rename_i dst _ mv _
      cases dst with
      | none => cases he; exact .src .basic
      | some x => cases mv with
        | none => cases he
        | some v => cases he; exact .src .basic
  | parLeft | parRight | parDone => cases hs
  | par | atomic | await => nomatch hs.src_inv
  | seq =>
      intro r' σ' he; cases he
      cases hs.src_inv with | seq h₁ h₂ => exact .seq (.src h₁) h₂
  | ite_true =>
      intro r' σ' he; cases he
      cases hs.src_inv with | ite h₁ _ => exact .src h₁
  | ite_false =>
      intro r' σ' he; cases he
      cases hs.src_inv with | ite _ h₂ => exact .src h₂
  | while_true =>
      intro r' σ' he; cases he
      cases hs.src_inv with | whileDo h => exact .seq (.src h) (.whileDo h)
  | call | lcall => intro r' σ' he; cases he; exact .frame (.src (Cmd.isSeq_toC _))
  | ret | retv_ok => intro r' σ' he; cases he; exact .ret
  | _ => intro r' σ' he; first | (cases he; done) | (cases he; exact .src .basic)

/-- A step preserves the big-step meaning backwards. -/
theorem rbig_of_step {r σ res} (h : CStep F r σ res) (hs : Rt.IsSeq r) :
    ∀ {r' σ' o}, res = .next r' σ' → RBig F r' σ' o → RBig F r σ o := by
  induction h with
  | lassign_ok hv => intro r' σ' o he ho; cases he; rw [RBig.skip_inv ho]; exact .src (.lassign_ok hv)
  | gassign_ok hv => intro r' σ' o he ho; cases he; rw [RBig.skip_inv ho]; exact .src (.gassign_ok hv)
  | store_ok hi hv h0 hl =>
      intro r' σ' o he ho; cases he; rw [RBig.skip_inv ho]; exact .src (.store_ok hi hv h0 hl)
  | havocL v => intro r' σ' o he ho; cases he; rw [RBig.skip_inv ho]; exact .src (.havocL v)
  | havocG v => intro r' σ' o he ho; cases he; rw [RBig.skip_inv ho]; exact .src (.havocG v)
  | assert_ok hb => intro r' σ' o he ho; cases he; rw [RBig.skip_inv ho]; exact .src (.assert_ok hb)
  | assume_ok hb => intro r' σ' o he ho; cases he; rw [RBig.skip_inv ho]; exact .src (.assume_ok hb)
  | ret => intro r' σ' o he ho; cases he; rw [RBig.ret_inv ho]; exact .src .ret
  | retv_ok hv => intro r' σ' o he ho; cases he; rw [RBig.ret_inv ho]; exact .src (.retv_ok hv)
  | call ha hp =>
      intro r' σ' o he ho; cases he
      cases ho with
      | frameNone hb => exact .src (.call_ok ha hp hb.src_inv_toC)
      | frameErr hb => exact .src (.call_err_body ha hp hb.src_inv_toC)
  | lcall ha hp =>
      intro r' σ' o he ho; cases he
      cases ho with
      | frameSome hb => exact .src (.lcall_ok ha hp hb.src_inv_toC)
      | frameNoval hb hv => exact .src (.lcall_noval ha hp hb.src_inv_toC hv)
      | frameErr hb => exact .src (.lcall_err_body ha hp hb.src_inv_toC)
  | seq =>
      intro r' σ' o he ho; cases he
      cases ho with
      | seq h₁ h₂ => exact .src (.seq_ok h₁.src_inv h₂)
      | seqErr h₁ => exact .src (.seq_err h₁.src_inv)
      | seqRet h₁ => exact .src (.seq_ret h₁.src_inv)
  | ite_true hb => intro r' σ' o he ho; cases he; exact .src (.ite_true hb ho.src_inv)
  | ite_false hb => intro r' σ' o he ho; cases he; exact .src (.ite_false hb ho.src_inv)
  | while_true hb =>
      intro r' σ' o he ho; cases he
      cases ho with
      | seq h₁ h₂ => exact .src (.while_true_ok hb h₁.src_inv h₂)
      | seqErr h₁ => exact .src (.while_true_err hb h₁.src_inv)
      | seqRet h₁ => exact .src (.while_true_ret hb h₁.src_inv)
  | while_false hb =>
      intro r' σ' o he ho; cases he; rw [RBig.skip_inv ho]; exact .src (.while_false hb)
  | seqStep hc ih =>
      intro r' σ' o he ho
      obtain ⟨r₀, rfl, rfl⟩ := StepRes.mapRt_eq_next he
      cases hs with
      | seq hs _ =>
          cases ho with
          | seq h₁ h₂ => exact .seq (ih hs rfl h₁) h₂
          | seqErr h₁ => exact .seqErr (ih hs rfl h₁)
          | seqRet h₁ => exact .seqRet (ih hs rfl h₁)
  | seqDone => intro r' σ' o he ho; cases he; exact .seq (.src .skip) ho.src_inv
  | seqRet => intro r' σ' o he ho; cases he; rw [RBig.ret_inv ho]; exact .seqRet .ret
  | frameStep hc ih =>
      intro r' σ' o he ho
      obtain ⟨r₀, rfl, rfl⟩ := StepRes.mapRt_eq_next he
      cases hs with
      | frame hs =>
          cases ho with
          | frameNone h₁ => exact .frameNone (ih hs rfl h₁)
          | frameSome h₁ => exact .frameSome (ih hs rfl h₁)
          | frameNoval h₁ hv => exact .frameNoval (ih hs rfl h₁) hv
          | frameErr h₁ => exact .frameErr (ih hs rfl h₁)
  | @frameDone dst ℓ σ =>
      intro r' σ' o he ho
      exact rbig_frame_returnTo (e := .ok σ) (.src .skip) he ho
  | @frameRet dst ℓ mv σ =>
      intro r' σ' o he ho
      exact rbig_frame_returnTo (e := .ret mv σ) .ret he ho
  | parLeft | parRight | parDone => cases hs
  | par | atomic | await => nomatch hs.src_inv
  | _ => intro r' σ' o he; cases he

/-- A faulting step is a faulting big-step meaning. -/
theorem rbig_of_fault {r σ res} (h : CStep F r σ res) (hs : Rt.IsSeq r) :
    ∀ {k}, res = .fault k → RBig F r σ (.error k) := by
  induction h with
  | lassign_err hk => intro k he; cases he; exact .src (.lassign_err hk)
  | gassign_err hk => intro k he; cases he; exact .src (.gassign_err hk)
  | store_oob hi hv hn => intro k he; cases he; exact .src (.store_oob hi hv hn)
  | store_err_idx hk => intro k he; cases he; exact .src (.store_err_idx hk)
  | store_err_val hi hk => intro k he; cases he; exact .src (.store_err_val hi hk)
  | assert_false hb => intro k he; cases he; exact .src (.assert_false hb)
  | assert_err hk => intro k he; cases he; exact .src (.assert_err hk)
  | assume_err hk => intro k he; cases he; exact .src (.assume_err hk)
  | retv_err hk => intro k he; cases he; exact .src (.retv_err hk)
  | call_err_args hk => intro k he; cases he; exact .src (.call_err_args hk)
  | call_undef ha hp => intro k he; cases he; exact .src (.call_undef ha hp)
  | lcall_err_args hk => intro k he; cases he; exact .src (.lcall_err_args hk)
  | lcall_undef ha hp => intro k he; cases he; exact .src (.lcall_undef ha hp)
  | ite_err hk => intro k he; cases he; exact .src (.ite_err hk)
  | while_err hk => intro k he; cases he; exact .src (.while_err hk)
  | seqStep hc ih =>
      intro k he
      cases hs with | seq hs _ => exact .seqErr (ih hs (StepRes.mapRt_eq_fault he))
  | frameStep hc ih =>
      intro k he
      cases hs with | frame hs => exact .frameErr (ih hs (StepRes.mapRt_eq_fault he))
  | @frameDone dst ℓ σ =>
      intro k he
      exact rbig_frame_returnTo_fault (e := .ok σ) (.src .skip) he
  | @frameRet dst ℓ mv σ =>
      intro k he
      exact rbig_frame_returnTo_fault (e := .ret mv σ) .ret he
  | parLeft | parRight | parDone => cases hs
  | par | atomic | await | await_err => nomatch hs.src_inv
  | _ => intro k he; cases he

/-- Steps preserve the big-step meaning backwards. -/
theorem rbig_of_steps {r σ r' σ' o} (h : Steps F r σ r' σ') (hs : Rt.IsSeq r)
    (ho : RBig F r' σ' o) : RBig F r σ o := by
  induction h with
  | refl => exact ho
  | step hc _ ih => exact rbig_of_step hc hs rfl (ih (hs.step hc rfl) ho)

/-- Steps keep a term sequential. -/
theorem Rt.IsSeq.steps {r σ r' σ'} (h : Steps F r σ r' σ') (hs : Rt.IsSeq r) : Rt.IsSeq r' := by
  induction h with
  | refl => exact hs
  | step hc _ ih => exact ih (hs.step hc rfl)

theorem bigStep_of_ends {c σ o} (h : Ends F (.src c.toC) σ o) : BigStep F c σ o := by
  have hs : Rt.IsSeq (.src c.toC) := .src c.isSeq_toC
  match o, h with
  | .ok (.ok _), h => exact (rbig_of_steps h hs (.src .skip)).src_inv_toC
  | .ok (.ret _ _), h => exact (rbig_of_steps h hs .ret).src_inv_toC
  | .error _, ⟨_, _, hss, he⟩ =>
      exact (rbig_of_steps hss hs (rbig_of_fault he (Rt.IsSeq.steps hss hs) rfl)).src_inv_toC

/-- **Adequacy.**  A sequential command's `BigStep` outcomes are exactly
    where the statement-by-statement execution of its embedding ends:
    `skip`, a return, or a fault. -/
theorem bigStep_iff_ends {c σ o} : BigStep F c σ o ↔ Ends F (.src c.toC) σ o :=
  ⟨ends_of_bigStep, bigStep_of_ends⟩

/-! ## Safety of a sequential thread -/

/-- A thread running the embedding of a sequential command is safe in the
    concurrent sense exactly when the command is `Safe`, the
    postcondition reading the exit's state (a return value is dropped at
    the end of a thread). -/
theorem csafe_cmd_iff {c σ} {Q : State → Prop} :
    CSafe F (.src c.toC) σ Q ↔ Safe F c σ (fun e => Q e.state) := by
  constructor
  · intro h o ho
    have he := ends_of_bigStep ho
    match o, he with
    | .ok (.ok σ'), he =>
        obtain ⟨_, h1, hq⟩ := h _ (Reach.of_steps he (.done rfl))
        cases h1
        exact ⟨_, rfl, hq⟩
    | .ok (.ret mv σ'), he =>
        obtain ⟨_, h1, hq⟩ := h _ (Reach.of_steps he (.done rfl))
        cases h1
        exact ⟨_, rfl, hq⟩
    | .error k, ⟨_, _, hs, hf⟩ =>
        obtain ⟨_, h1, -⟩ := h _ (Reach.of_steps hs (.fault hf))
        cases h1
  · intro h o ho
    rcases Reach.iff_steps.1 ho with ⟨r', σ', hss, hd, rfl⟩ | ⟨r', σ', k, hss, hf, rfl⟩
    · rcases Rt.isDone_iff.1 hd with rfl | ⟨mv, rfl⟩
      · obtain ⟨e, he, hq⟩ := h _ (bigStep_of_ends (o := .ok (.ok σ')) hss)
        cases he
        exact ⟨_, rfl, hq⟩
      · obtain ⟨e, he, hq⟩ := h _ (bigStep_of_ends (o := .ok (.ret mv σ')) hss)
        cases he
        exact ⟨_, rfl, hq⟩
    · obtain ⟨e, he, -⟩ := h _ (bigStep_of_ends (o := .error k) ⟨r', σ', hss, hf⟩)
      cases he

end LHL.Conc
