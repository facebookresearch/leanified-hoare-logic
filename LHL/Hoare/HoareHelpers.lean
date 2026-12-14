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
  Helpers for proving programs with the Hoare method (untrusted; every
  lemma is proved from the rules of `LHL/Hoare/Hoare.lean`, by induction
  on commands or derivations: nothing here goes through the semantics,
  and this module does not import `LHL/Hoare/HoareSoundAndComplete.lean`).
  This module is the scope of a task.

  * Simp set `hoare_simp_set`, used through the tactics `hoare_simp` and
    `hoare_simp_omega` (nothing is added to Lean's default simp set): the
    state accessors of the notation (`σ.lv`, `σ.gv`, `σ.arr`) unfold to
    `σ.loc`, `σ.glob.vars`, `σ.glob.arrs`; the state updates (`updLocal`,
    `updGVar`, `updArr`, `afterCall`, `afterLCall`, `calleeEntry`)
    project; the shared lemmas of `LHL.Lib.Eval` and `LHL.Lib.Data`
    (namespace `LHL.Lib`, listed in the section "Simp set: evaluation and
    data"): evaluation equations per constructor, an array read in the
    normal form `l[i]?.getD 0` behind one bounds test, short-circuit guards
    compared to a truth value as propositions on their operands, the value
    of every integer and bit-vector operator and cast as an `Int` formula,
    parameters bound for any argument list, `upd` decided on two names,
    reads after a store; exits (`Exit.state`, `Exit.retVal`, `SeqPost`,
    `OkPost`) and `Contract.returning/void/framed` reduce on constructors.
    So `hoare_simp` evaluates a verification condition over concrete
    syntax.
  * Inversion: `inv_skip`, …, `inv_whileDo`: what a derivation of each
    command shape says (the rules are syntax-directed, so a derivation of
    `c` ends with the rule of `c`).
  * Structural rules: `consequence` (`strengthen`, `weaken`,
    `weaken_exits`), `conj`, `forall_pre`, `exists_elim`, `disj`,
    `pre_false`, `pointwise`; dead branches `ite_of_true`, `ite_of_false`;
    shapes `seq_ok`, `while_inv`, `ite_bv`; regrouping `seq_assoc`,
    `seq_assoc'`; unrolling `while_unfold`.
  * The frame rule `frame` over what a command leaves alone
    (`writesLocal`, `writesGVar`, `writesArr`, `Agree`, read with
    `Agree.loc`, `Agree.gvar`, `Agree.arr`), and its corollaries
    `frame_conj`, `frame_var`, `frame_gvar`, `frame_arr`; the loop rule
    `while_framed`, whose invariant is indexed by the loop-entry state
    and gets the loop's frame for free.
  * Expressions without faults: `exprTotal`, `bexprTotal` (no array
    read, no division), `evalExpr_total`, `evalExpr_of_total`, the total
    value `exprVal`; shortcuts `assign_total`, `gassign_total`,
    `assign_seq`, `seq_assign`, and `store_cont` (a store with the
    postcondition stated of every state agreeing with the update).
  * Backward rules `skip_bw`, `lassign_bw`, …, `seq_bw`, `ite_bw`,
    `while_bw`, `while_seq_bw`, `while_framed_bw`, and for calls through
    a list of `Contract`s `call_returning_bw`, `lcall_returning_bw`,
    `call_void_bw` and their `_framed_bw` forms: each rule
    with the weakest precondition it allows, so a derivation follows the
    program and leaves one verification condition.
  * Contract tables from `Contract`s: `specContracts_valid`, the call
    rules `call_spec`, `lcall_spec`, `lcall_returning`, `call_returning`,
    `call_void`, and for framed contracts (`Contract.framed`) `call_framed`,
    `lcall_framed`, `lcall_returning_framed`, `call_returning_framed`,
    `call_void_framed`; task statements `programProvable_of_valid`,
    `programProvable_of_specs`, `programProvable_of_main`.
  * Tactics: `hoare_simp` (the simp set), `hoare_simp_omega` (the same,
    `omega` discharging side conditions), `hoare_bw` (backward rules
    through the program, calls included, stopping at loops),
    `hoare_vcg` (`strengthen` and `hoare_bw`; `hoare_vcg [I₁, …]` also
    through loops, one invariant each), `hoare_while I` and the finisher
    `hoare_arith`; see the last section.
-/

import Lean.Elab.Tactic.Simproc
import LHL.Notation
import LHL.Interp.Sound
import LHL.Hoare.Hoare

namespace LHL.Hoare

open LHL

/-! ## Simp set: states -/

@[hoare_simp_set] theorem state_lv (σ : State) (x : Var) : σ.lv x = σ.loc x := rfl
@[hoare_simp_set] theorem state_gv (σ : State) (gx : GVar) : σ.gv gx = σ.glob.vars gx := rfl
@[hoare_simp_set] theorem state_arr (σ : State) (ga : GAVar) : σ.arr ga = σ.glob.arrs ga := rfl
@[hoare_simp_set] theorem globalState_gv (γ : GlobalState) (gx : GVar) : γ.gv gx = γ.vars gx := rfl
@[hoare_simp_set] theorem globalState_arr (γ : GlobalState) (ga : GAVar) : γ.arr ga = γ.arrs ga := rfl

@[hoare_simp_set] theorem updLocal_loc (σ : State) (x : Var) (v : Int) :
    (σ.updLocal x v).loc = upd σ.loc x v := rfl
@[hoare_simp_set] theorem updLocal_glob (σ : State) (x : Var) (v : Int) :
    (σ.updLocal x v).glob = σ.glob := rfl
@[hoare_simp_set] theorem updGVar_loc (σ : State) (gx : GVar) (v : Int) :
    (σ.updGVar gx v).loc = σ.loc := rfl
@[hoare_simp_set] theorem updGVar_vars (σ : State) (gx : GVar) (v : Int) :
    (σ.updGVar gx v).glob.vars = upd σ.glob.vars gx v := rfl
@[hoare_simp_set] theorem updGVar_arrs (σ : State) (gx : GVar) (v : Int) :
    (σ.updGVar gx v).glob.arrs = σ.glob.arrs := rfl
@[hoare_simp_set] theorem updArr_loc (σ : State) (ga : GAVar) (l : List Int) :
    (σ.updArr ga l).loc = σ.loc := rfl
@[hoare_simp_set] theorem updArr_vars (σ : State) (ga : GAVar) (l : List Int) :
    (σ.updArr ga l).glob.vars = σ.glob.vars := rfl
@[hoare_simp_set] theorem updArr_arrs (σ : State) (ga : GAVar) (l : List Int) :
    (σ.updArr ga l).glob.arrs = upd σ.glob.arrs ga l := rfl

@[hoare_simp_set] theorem afterCall_loc (σ : State) (e : Exit) : (afterCall σ e).loc = σ.loc := rfl
@[hoare_simp_set] theorem afterCall_glob (σ : State) (e : Exit) :
    (afterCall σ e).glob = e.state.glob := rfl
@[hoare_simp_set] theorem afterLCall_loc (σ : State) (x : Var) (v : Int) (e : Exit) :
    (afterLCall σ x v e).loc = upd σ.loc x v := rfl
@[hoare_simp_set] theorem afterLCall_glob (σ : State) (x : Var) (v : Int) (e : Exit) :
    (afterLCall σ x v e).glob = e.state.glob := rfl


/-! ## Simp set: evaluation and data

The shared lemmas of `LHL/Lib/Eval.lean` and `LHL/Lib/Data.lean`
(namespace `LHL.Lib`), tagged into the method's simp set:

* one evaluation equation per `Expr`/`BExpr` constructor, in `Except.bind`
  form (`bind_ok`/`bind_error`/`ite_bind` finish once the operands are
  known); an array read is `l[i.toNat]?.getD 0` behind one bounds test;
  `&&?`/`||?` with a symbolic left operand become an `if`;
* the value of every operator: the integer ones by case, the bit-vector
  ones as `Int` formulas on residues (`a % 2 ^ w`, `a.bmod (2 ^ w)`), the
  division-like ones keeping their fault behind `if divisor = 0`;
* calls: `assignParams_cons'` (any argument list: a symbolic one reads
  `vs[k]?.getD 0`), `calleeEntry` projections;
* data: `upd` decided on two names (`upd_apply`), overwritten
  (`upd_upd_same`) or restored (`upd_eta`); reads after a store
  (`getD_set`, an `if` on the indices), lengths, reads of literal lists
  and of `take`/`drop`/`replicate`/`append`/`map`; the sum and count
  after a store and of a one-longer prefix (under their bound);
  `(i + k).toNat` with `0 ≤ i`.

Not in the set: commutations (`upd_comm`, `set_comm`), and the lemmas
that leave the normal form or choose a shape (`getD_eq_getElem`,
`take_succ_getD`, `swap_perm`, `ext_getD`, `pairwise_iff_getD`, …);
use them by name. -/

attribute [hoare_simp_set] Lib.bind_ok Lib.bind_error Lib.ite_bind
  Lib.evalExpr_lit Lib.evalExpr_lvar Lib.evalExpr_gvar Lib.evalExpr_aread
  Lib.evalExpr_intBinop Lib.evalExpr_intUnop Lib.evalExpr_bvLit Lib.evalExpr_bvCast
  Lib.evalExpr_bvSCast Lib.evalExpr_bvUnop Lib.evalExpr_bvBinop Lib.evalArgs_nil Lib.evalArgs_cons
  Lib.evalBExpr_tt Lib.evalBExpr_ff Lib.evalBExpr_intCmp Lib.evalBExpr_bvCmp Lib.evalBExpr_not
  Lib.evalBExpr_and Lib.evalBExpr_or
  Lib.intBinop_add Lib.intBinop_sub Lib.intBinop_mul Lib.intBinop_div Lib.intBinop_mod
  Lib.intUnop_neg Lib.intCmp_eq Lib.intCmp_ne Lib.intCmp_lt Lib.intCmp_le Lib.intCmp_gt
  Lib.intCmp_ge
  Lib.val_ofVal Lib.toInt_ofVal Lib.bvUnop_neg Lib.bvUnop_not Lib.bvBinop_add Lib.bvBinop_sub
  Lib.bvBinop_mul Lib.bvBinop_udiv Lib.bvBinop_urem Lib.bvBinop_sdiv Lib.bvBinop_srem
  Lib.bvBinop_and Lib.bvBinop_or Lib.bvBinop_xor Lib.bvBinop_shl Lib.bvBinop_lshr
  Lib.bvBinop_ashr Lib.bvCmp_eq Lib.bvCmp_ne Lib.bvCmp_ult Lib.bvCmp_ule Lib.bvCmp_ugt
  Lib.bvCmp_uge Lib.bvCmp_slt Lib.bvCmp_sle Lib.bvCmp_sgt Lib.bvCmp_sge
  Lib.assignParams_nil Lib.assignParams_cons' Lib.calleeEntry_loc Lib.calleeEntry_glob
  Lib.upd_apply Lib.upd_upd_same Lib.upd_eta
  Lib.getD_set Lib.length_set Lib.set_getD_self Lib.set_set_same Lib.getD_nil
  Lib.getD_cons_zero Lib.getD_cons_succ Lib.getD_take Lib.getD_drop Lib.getD_replicate
  Lib.getD_append Lib.getD_map Lib.getD_of_le_length Lib.sum_set Lib.count_set
  Lib.take_set_of_le Lib.drop_set_of_lt Lib.sum_take_succ Lib.count_take_succ
  Lib.toNat_add_nat Lib.toNat_add_one Lib.toNat_natCast
  Contract.framed_pre Contract.framed_post
  Expr.ofNat_def Expr.neg_def Expr.add_def Expr.sub_def Expr.mul_def
  Expr.div_def Expr.mod_def Var.mk.injEq GVar.mk.injEq GAVar.mk.injEq PName.mk.injEq

/-! Short circuit.  A guard compared to a truth value (the premises of
`ite`, `whileDo`, `assert`, and the branch hypotheses) becomes a
proposition on its operands; the right operand of `&&?`/`||?` is
constrained only where it is evaluated.  The shared iff lemmas
(`Lib.evalBExpr_and_eq_true`, …) are tagged `↓`: they fire before the
evaluation equation, which would leave an `if` on the left operand.  The guard premises
`∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → …)` of `assume`, `ite_bw`,
`while_bw` and `while_inv` are first split into "the guard evaluates"
and one implication per value (`exists_ok_imp_*`). -/

section ShortCircuit

variable {σ : State}

/-- A guard premise with its true case: the guard evaluates, and what
    holds when it is true. -/
theorem exists_ok_imp_true {r : Except Fault Bool} {R : Prop} :
    (∃ bv, r = .ok bv ∧ (bv = true → R)) ↔ (∃ bv, r = .ok bv) ∧ (r = .ok true → R) := by
  constructor
  · rintro ⟨bv, rfl, h⟩
    exact ⟨⟨bv, rfl⟩, fun h' => h (by cases h'; rfl)⟩
  · rintro ⟨⟨bv, rfl⟩, h⟩
    exact ⟨bv, rfl, fun h' => h (by rw [h'])⟩

/-- A guard premise with its false case. -/
theorem exists_ok_imp_false {r : Except Fault Bool} {R : Prop} :
    (∃ bv, r = .ok bv ∧ (bv = false → R)) ↔ (∃ bv, r = .ok bv) ∧ (r = .ok false → R) := by
  constructor
  · rintro ⟨bv, rfl, h⟩
    exact ⟨⟨bv, rfl⟩, fun h' => h (by cases h'; rfl)⟩
  · rintro ⟨⟨bv, rfl⟩, h⟩
    exact ⟨bv, rfl, fun h' => h (by rw [h'])⟩

/-- A guard premise with both cases. -/
theorem exists_ok_imp_both {r : Except Fault Bool} {R₁ R₂ : Prop} :
    (∃ bv, r = .ok bv ∧ (bv = true → R₁) ∧ (bv = false → R₂)) ↔
      (∃ bv, r = .ok bv) ∧ (r = .ok true → R₁) ∧ (r = .ok false → R₂) := by
  constructor
  · rintro ⟨bv, rfl, h₁, h₂⟩
    exact ⟨⟨bv, rfl⟩, fun h' => h₁ (by cases h'; rfl), fun h' => h₂ (by cases h'; rfl)⟩
  · rintro ⟨⟨bv, rfl⟩, h₁, h₂⟩
    exact ⟨bv, rfl, fun h' => h₁ (by rw [h']), fun h' => h₂ (by rw [h'])⟩

end ShortCircuit

attribute [hoare_simp_set ↓] Lib.evalBExpr_not_eq Lib.evalBExpr_and_eq_true
  Lib.evalBExpr_and_eq_false Lib.evalBExpr_or_eq_true Lib.evalBExpr_or_eq_false
  Lib.evalBExpr_not_defined Lib.evalBExpr_and_defined Lib.evalBExpr_or_defined
  exists_ok_imp_true exists_ok_imp_false exists_ok_imp_both

/-! ## Simp set: exits and contracts -/

@[hoare_simp_set] theorem exit_state_ok (σ : State) : (Exit.ok σ).state = σ := rfl
@[hoare_simp_set] theorem exit_state_ret (mv : Option Int) (σ : State) : (Exit.ret mv σ).state = σ := rfl
@[hoare_simp_set] theorem exit_retVal_ok (σ : State) : (Exit.ok σ).retVal = none := rfl
@[hoare_simp_set] theorem exit_retVal_ret (mv : Option Int) (σ : State) :
    (Exit.ret mv σ).retVal = mv := rfl

@[hoare_simp_set] theorem seqPost_ok (R : Assn) (Q : Exit → Prop) (σ : State) :
    SeqPost R Q (.ok σ) = R σ := rfl
@[hoare_simp_set] theorem seqPost_ret (R : Assn) (Q : Exit → Prop) (mv : Option Int) (σ : State) :
    SeqPost R Q (.ret mv σ) = Q (.ret mv σ) := rfl

@[hoare_simp_set] theorem returning_pre {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} :
    (Contract.returning pre post).pre = pre := rfl
@[hoare_simp_set] theorem returning_post_ret_some {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {i : InitialState} {v : Int} {σ : State} :
    (Contract.returning pre post).post i (.ret (some v) σ) = post i v σ.glob := rfl
@[hoare_simp_set] theorem returning_post_ret_none {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {i : InitialState} {σ : State} :
    (Contract.returning pre post).post i (.ret none σ) = False := rfl
@[hoare_simp_set] theorem returning_post_ok {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {i : InitialState} {σ : State} :
    (Contract.returning pre post).post i (.ok σ) = False := rfl
@[hoare_simp_set] theorem void_pre {pre : InitialState → Prop} {post : InitialState → GlobalState → Prop} :
    (Contract.void pre post).pre = pre := rfl
@[hoare_simp_set] theorem void_post_ok {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {i : InitialState} {σ : State} :
    (Contract.void pre post).post i (.ok σ) = post i σ.glob := rfl
@[hoare_simp_set] theorem void_post_ret_none {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {i : InitialState} {σ : State} :
    (Contract.void pre post).post i (.ret none σ) = post i σ.glob := rfl
@[hoare_simp_set] theorem void_post_ret_some {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {i : InitialState} {v : Int} {σ : State} :
    (Contract.void pre post).post i (.ret (some v) σ) = False := rfl

/-- The postcondition of a command that falls through to `R` and never
    returns. -/
def OkPost (R : Assn) : Exit → Prop
  | .ok σ => R σ
  | .ret _ _ => False

@[hoare_simp_set] theorem okPost_ok (R : Assn) (σ : State) : OkPost R (.ok σ) = R σ := rfl
@[hoare_simp_set] theorem okPost_ret (R : Assn) (mv : Option Int) (σ : State) :
    OkPost R (.ret mv σ) = False := rfl

/-! ## The simp set of the method: `hoare_simp`

`hoare_simp` is `simp only` with the simp set `hoare_simp_set`
(registered in `LHL/Hoare/Hoare.lean`; here: the lemmas above, the
evaluation functions of the core and the arithmetic notation of
`LHL.Notation`) and a fixed list of logical, literal and arithmetic
lemmas and simprocs of Lean core, listed by name below.  It evaluates
expressions and guards on concrete syntax (short-circuit guards become
propositions, array reads reach `l[i]?.getD 0` once their bounds are
known), projects state updates, decides `upd` on two distinct literal
names, and reduces exits; nothing is added to Lean's default simp set.
`hoare_simp [h, …]` adds lemmas or hypotheses, `hoare_simp at h` works on
a hypothesis.  Side conditions (an array bound, a divisor) are
discharged from the given facts.

`hoare_simp_omega [h, …]` is the same with `omega` as discharger (and
`ite_eq_left`/`ite_eq_right`): an `if` whose condition follows linearly
from the hypotheses in context (a read's bounds, a nonzero divisor, a
`toNat` index) is resolved. -/

open Lean Meta in
/-- An `if` whose condition was rewritten definitionally (by an `rfl`
    lemma such as `updLocal_loc`) keeps the `Decidable` instance of the
    old condition; `ite_eq_left`/`ite_eq_right` then no longer match it.
    This step puts back the instance of the current condition, when the
    two are definitionally equal (so the term does not change). -/
dsimproc iteDecRefresh (@ite _ _ _ _ _) := fun e => do
  let_expr ite α c inst t el := e | return .continue
  let dec := mkApp (mkConst ``Decidable) c
  if (← inferType inst) == dec then return .continue
  let .some inst' ← trySynthInstance dec | return .continue
  unless ← withDefault (isDefEq inst inst') do return .continue
  return .visit (mkApp5 e.getAppFn α c inst' t el)

/-- The method's simp set: see the section header. -/
syntax (name := hoareSimp) "hoare_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

/-- `hoare_simp` with `omega` discharging side conditions: see the
    section header. -/
syntax (name := hoareSimpOmega) "hoare_simp_omega" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

/-- The common expansion of `hoare_simp` and `hoare_simp_omega`. -/
syntax "hoare_simp_core" (" omega")? (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| hoare_simp_core $[omega%$o]? $[[$xs,*]]? $[$loc]?) => do
    let xs : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) :=
      match xs with
      | some xs => xs.getElems
      | none => #[]
    let d ← match o with
      | some _ => some <$> `(Lean.Parser.Tactic.discharger| (disch := omega))
      | none => pure none
    `(tactic| simp $[$d]? only [hoare_simp_set, iteDecRefresh, List.getD_eq_getElem?_getD,
        -- logic (Lean core)
        Except.ok.injEq, Option.some.injEq, exists_eq_left, exists_eq_left', exists_eq',
        exists_eq_right, exists_and_left, and_imp, forall_eq, forall_eq', forall_eq_apply_imp_iff,
        exists_const, and_true, true_and, and_self, imp_self, implies_true, true_implies,
        forall_const, eq_self_iff_true, ite_true, ite_false, ↓reduceIte,
        decide_eq_true_eq, decide_eq_false_iff_not, Bool.true_eq_false, Bool.false_eq_true,
        Bool.not_true, Bool.not_false, Bool.not_not, Bool.not_eq_true', Bool.not_eq_false',
        false_implies, not_false_eq_true, not_true_eq_false, true_iff, false_iff, iff_true,
        iff_false, iff_self,
        ne_eq, gt_iff_lt, ge_iff_le, Int.not_lt, Int.not_le, Int.le_refl, Int.lt_irrefl,
        -- literals and arithmetic normalisation (Lean core simprocs and lemmas)
        String.reduceEq, Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceNeg,
        Int.reduceLE, Int.reduceLT, Int.reduceEq, Int.reduceToNat, Nat.reduceAdd,
        Nat.reduceSub, Int.add_sub_cancel, Int.sub_add_cancel, decide_true, decide_false,
        Int.natCast_nonneg, Int.toNat_natCast, false_and, and_false, or_false, false_or,
        true_or, or_true, exists_false, Int.reducePow, Int.reduceMod, Int.reduceDiv,
        Nat.reducePow, Nat.reduceMul, Int.ediv_one, Int.emod_one, Int.add_zero, Int.zero_add,
        Int.sub_zero, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul,
        -- literal lists (argument lists, contracts reading `args[k]?.getD 0`)
        List.cons.injEq, List.length_cons, List.length_nil, Nat.zero_add, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none,
        List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_tail, List.tail_cons,
        List.tail_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, not_or,
        $xs,*] $[$loc]?)

macro_rules
  | `(tactic| hoare_simp $[[$xs,*]]? $[$loc]?) =>
    `(tactic| hoare_simp_core $[[$xs,*]]? $[$loc]?)
  | `(tactic| hoare_simp_omega $[[$xs,*]]? $[$loc]?) => do
    let xs : Array (Lean.TSyntax ``Lean.Parser.Tactic.simpLemma) :=
      match xs with
      | some xs => xs.getElems
      | none => #[]
    let xs := #[← `(Lean.Parser.Tactic.simpLemma| ite_eq_left),
      ← `(Lean.Parser.Tactic.simpLemma| ite_eq_right)] ++ xs
    `(tactic| hoare_simp_core omega [$xs,*] $[$loc]?)

variable {F : ProcTable} {Γ : Contracts}

/-! ## Inversion

The rules are syntax-directed and there is no consequence constructor,
so a derivation of a command ends with that command's rule: each lemma
returns its premises. -/

section Inversion

variable {P : Assn} {Q : Exit → Prop}

theorem inv_skip (h : HoareP F Γ P .skip Q) : ∀ σ, P σ → Q (.ok σ) := by
  cases h; assumption

theorem inv_lassign {x : Var} {e : Expr} (h : HoareP F Γ P (.lassign x e) Q) :
    ∀ σ, P σ → ∃ v, evalExpr e σ = .ok v ∧ Q (.ok (σ.updLocal x v)) := by
  cases h; assumption

theorem inv_gassign {gx : GVar} {e : Expr} (h : HoareP F Γ P (.gassign gx e) Q) :
    ∀ σ, P σ → ∃ v, evalExpr e σ = .ok v ∧ Q (.ok (σ.updGVar gx v)) := by
  cases h; assumption

theorem inv_store {ga : GAVar} {idx val : Expr} (h : HoareP F Γ P (.store ga idx val) Q) :
    ∀ σ, P σ → ∃ i v, evalExpr idx σ = .ok i ∧ evalExpr val σ = .ok v ∧
      0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length ∧
      Q (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))) := by
  cases h; assumption

theorem inv_havocL {x : Var} (h : HoareP F Γ P (.havocL x) Q) :
    ∀ σ, P σ → ∀ v, Q (.ok (σ.updLocal x v)) := by
  cases h; assumption

theorem inv_havocG {gx : GVar} (h : HoareP F Γ P (.havocG gx) Q) :
    ∀ σ, P σ → ∀ v, Q (.ok (σ.updGVar gx v)) := by
  cases h; assumption

theorem inv_assert {b : BExpr} (h : HoareP F Γ P (.assert b) Q) :
    ∀ σ, P σ → evalBExpr b σ = .ok true ∧ Q (.ok σ) := by
  cases h; assumption

theorem inv_assume {b : BExpr} (h : HoareP F Γ P (.assume b) Q) :
    ∀ σ, P σ → ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → Q (.ok σ)) := by
  cases h; assumption

theorem inv_ret (h : HoareP F Γ P .ret Q) : ∀ σ, P σ → Q (.ret none σ) := by
  cases h; assumption

theorem inv_retv {e : Expr} (h : HoareP F Γ P (.retv e) Q) :
    ∀ σ, P σ → ∃ v, evalExpr e σ = .ok v ∧ Q (.ret (some v) σ) := by
  cases h; assumption

theorem inv_call {p : PName} {args : List Expr} (h : HoareP F Γ P (.call p args) Q) :
    ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      (Γ p).pre (σ.glob, vs) ∧
      ∀ e, (Γ p).post (σ.glob, vs) e → Q (.ok (afterCall σ e)) := by
  cases h; assumption

theorem inv_lcall {x : Var} {p : PName} {args : List Expr}
    (h : HoareP F Γ P (.lcall x p args) Q) :
    ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      (Γ p).pre (σ.glob, vs) ∧
      ∀ e, (Γ p).post (σ.glob, vs) e →
        ∃ v, e.retVal = some v ∧ Q (.ok (afterLCall σ x v e)) := by
  cases h; assumption

theorem inv_seq {c₁ c₂ : Cmd} (h : HoareP F Γ P (.seq c₁ c₂) Q) :
    ∃ R, HoareP F Γ P c₁ (SeqPost R Q) ∧ HoareP F Γ R c₂ Q := by
  cases h with | seq h₁ h₂ => exact ⟨_, h₁, h₂⟩

theorem inv_ite {b : BExpr} {c₁ c₂ : Cmd} (h : HoareP F Γ P (.ite b c₁ c₂) Q) :
    (∀ σ, P σ → ∃ bv, evalBExpr b σ = .ok bv) ∧
    HoareP F Γ (fun σ => P σ ∧ evalBExpr b σ = .ok true) c₁ Q ∧
    HoareP F Γ (fun σ => P σ ∧ evalBExpr b σ = .ok false) c₂ Q := by
  cases h with | ite hg h₁ h₂ => exact ⟨hg, h₁, h₂⟩

theorem inv_whileDo {b : BExpr} {c : Cmd} (h : HoareP F Γ P (.whileDo b c) Q) :
    ∃ I : Assn, (∀ σ, P σ → I σ) ∧ (∀ σ, I σ → ∃ bv, evalBExpr b σ = .ok bv) ∧
      HoareP F Γ (fun σ => I σ ∧ evalBExpr b σ = .ok true) c (LoopPost I Q) ∧
      (∀ σ, I σ → evalBExpr b σ = .ok false → Q (.ok σ)) := by
  cases h with | whileDo hi hg hb hx => exact ⟨_, hi, hg, hb, hx⟩

end Inversion

/-! ## Consequence -/

/-- The consequence rule: strengthen the precondition, weaken the
    postcondition. -/
theorem consequence {P : Assn} {c : Cmd} {Q : Exit → Prop} (h : HoareP F Γ P c Q) :
    ∀ {P' : Assn} {Q' : Exit → Prop},
      (∀ σ, P' σ → P σ) → (∀ e, Q e → Q' e) → HoareP F Γ P' c Q' := by
  induction h with
  | skip h =>
      intro P' Q' hp hq
      exact .skip fun σ hσ => hq _ (h σ (hp σ hσ))
  | lassign h =>
      intro P' Q' hp hq
      refine .lassign fun σ hσ => ?_
      obtain ⟨v, he, hQ⟩ := h σ (hp σ hσ)
      exact ⟨v, he, hq _ hQ⟩
  | gassign h =>
      intro P' Q' hp hq
      refine .gassign fun σ hσ => ?_
      obtain ⟨v, he, hQ⟩ := h σ (hp σ hσ)
      exact ⟨v, he, hq _ hQ⟩
  | store h =>
      intro P' Q' hp hq
      refine .store fun σ hσ => ?_
      obtain ⟨i, v, hi, hv, h0, hlt, hQ⟩ := h σ (hp σ hσ)
      exact ⟨i, v, hi, hv, h0, hlt, hq _ hQ⟩
  | havocL h =>
      intro P' Q' hp hq
      exact .havocL fun σ hσ v => hq _ (h σ (hp σ hσ) v)
  | havocG h =>
      intro P' Q' hp hq
      exact .havocG fun σ hσ v => hq _ (h σ (hp σ hσ) v)
  | assert h =>
      intro P' Q' hp hq
      exact .assert fun σ hσ => ⟨(h σ (hp σ hσ)).1, hq _ (h σ (hp σ hσ)).2⟩
  | assume h =>
      intro P' Q' hp hq
      refine .assume fun σ hσ => ?_
      obtain ⟨bv, hb, hQ⟩ := h σ (hp σ hσ)
      exact ⟨bv, hb, fun ht => hq _ (hQ ht)⟩
  | ret h =>
      intro P' Q' hp hq
      exact .ret fun σ hσ => hq _ (h σ (hp σ hσ))
  | retv h =>
      intro P' Q' hp hq
      refine .retv fun σ hσ => ?_
      obtain ⟨v, he, hQ⟩ := h σ (hp σ hσ)
      exact ⟨v, he, hq _ hQ⟩
  | call h =>
      intro P' Q' hp hq
      refine .call fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hf, hpre, hpost⟩ := h σ (hp σ hσ)
      exact ⟨vs, proc, ha, hf, hpre, fun e he => hq _ (hpost e he)⟩
  | lcall h =>
      intro P' Q' hp hq
      refine .lcall fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hf, hpre, hpost⟩ := h σ (hp σ hσ)
      refine ⟨vs, proc, ha, hf, hpre, fun e he => ?_⟩
      obtain ⟨v, hv, hQ⟩ := hpost e he
      exact ⟨v, hv, hq _ hQ⟩
  | seq _ _ ih₁ ih₂ =>
      intro P' Q' hp hq
      refine .seq (ih₁ hp fun e he => ?_) (ih₂ (fun _ h => h) hq)
      cases e with
      | ok σ => exact he
      | ret mv σ => exact hq _ he
  | ite hg _ _ ih₁ ih₂ =>
      intro P' Q' hp hq
      exact .ite (fun σ hσ => hg σ (hp σ hσ))
        (ih₁ (fun σ hσ => ⟨hp σ hσ.1, hσ.2⟩) hq) (ih₂ (fun σ hσ => ⟨hp σ hσ.1, hσ.2⟩) hq)
  | whileDo hinit hg _ hexit ih =>
      intro P' Q' hp hq
      refine .whileDo (fun σ hσ => hinit σ (hp σ hσ)) hg (ih (fun _ h => h) fun e he => ?_)
        (fun σ hI hf => hq _ (hexit σ hI hf))
      cases e with
      | ok σ => exact he
      | ret mv σ => exact hq _ he

theorem strengthen {P P' : Assn} {c : Cmd} {Q : Exit → Prop} (h : HoareP F Γ P c Q)
    (hp : ∀ σ, P' σ → P σ) : HoareP F Γ P' c Q :=
  consequence h hp fun _ h => h

theorem weaken {P : Assn} {c : Cmd} {Q Q' : Exit → Prop} (h : HoareP F Γ P c Q)
    (hq : ∀ e, Q e → Q' e) : HoareP F Γ P c Q' :=
  consequence h (fun _ h => h) hq

/-- `SeqPost` is monotone. -/
theorem SeqPost.mono {R R' : Assn} {Q Q' : Exit → Prop} (hr : ∀ σ, R σ → R' σ)
    (hq : ∀ e, Q e → Q' e) : ∀ e, SeqPost R Q e → SeqPost R' Q' e
  | .ok σ, h => hr σ h
  | .ret _ _, h => hq _ h

/-! ## Conjunction -/

/-- The conjunction rule.  It needs no hypothesis on the contract
    table: evaluation and the procedure table are deterministic, so the
    two derivations agree on the argument values and the callee. -/
theorem conj {c : Cmd} :
    ∀ {P₁ P₂ : Assn} {Q₁ Q₂ : Exit → Prop},
      HoareP F Γ P₁ c Q₁ → HoareP F Γ P₂ c Q₂ →
      HoareP F Γ (fun σ => P₁ σ ∧ P₂ σ) c (fun e => Q₁ e ∧ Q₂ e) := by
  induction c with
  | skip =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | skip h₁ => cases h₂ with | skip h₂ =>
      exact .skip fun σ hσ => ⟨h₁ σ hσ.1, h₂ σ hσ.2⟩
  | lassign x e =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | lassign h₁ => cases h₂ with | lassign h₂ =>
      refine .lassign fun σ hσ => ?_
      obtain ⟨v, he, hq₁⟩ := h₁ σ hσ.1
      obtain ⟨v', he', hq₂⟩ := h₂ σ hσ.2
      rw [he] at he'; cases he'
      exact ⟨v, he, hq₁, hq₂⟩
  | gassign x e =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | gassign h₁ => cases h₂ with | gassign h₂ =>
      refine .gassign fun σ hσ => ?_
      obtain ⟨v, he, hq₁⟩ := h₁ σ hσ.1
      obtain ⟨v', he', hq₂⟩ := h₂ σ hσ.2
      rw [he] at he'; cases he'
      exact ⟨v, he, hq₁, hq₂⟩
  | store ga idx val =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | store h₁ => cases h₂ with | store h₂ =>
      refine .store fun σ hσ => ?_
      obtain ⟨i, v, hi, hv, h0, hlt, hq₁⟩ := h₁ σ hσ.1
      obtain ⟨i', v', hi', hv', -, -, hq₂⟩ := h₂ σ hσ.2
      rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'
      exact ⟨i, v, hi, hv, h0, hlt, hq₁, hq₂⟩
  | havocL x =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | havocL h₁ => cases h₂ with | havocL h₂ =>
      exact .havocL fun σ hσ v => ⟨h₁ σ hσ.1 v, h₂ σ hσ.2 v⟩
  | havocG x =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | havocG h₁ => cases h₂ with | havocG h₂ =>
      exact .havocG fun σ hσ v => ⟨h₁ σ hσ.1 v, h₂ σ hσ.2 v⟩
  | assert b =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | assert h₁ => cases h₂ with | assert h₂ =>
      exact .assert fun σ hσ => ⟨(h₁ σ hσ.1).1, (h₁ σ hσ.1).2, (h₂ σ hσ.2).2⟩
  | assume b =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | assume h₁ => cases h₂ with | assume h₂ =>
      refine .assume fun σ hσ => ?_
      obtain ⟨bv, hb, hq₁⟩ := h₁ σ hσ.1
      obtain ⟨bv', hb', hq₂⟩ := h₂ σ hσ.2
      rw [hb] at hb'; cases hb'
      exact ⟨bv, hb, fun ht => ⟨hq₁ ht, hq₂ ht⟩⟩
  | ret =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | ret h₁ => cases h₂ with | ret h₂ =>
      exact .ret fun σ hσ => ⟨h₁ σ hσ.1, h₂ σ hσ.2⟩
  | retv e =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | retv h₁ => cases h₂ with | retv h₂ =>
      refine .retv fun σ hσ => ?_
      obtain ⟨v, he, hq₁⟩ := h₁ σ hσ.1
      obtain ⟨v', he', hq₂⟩ := h₂ σ hσ.2
      rw [he] at he'; cases he'
      exact ⟨v, he, hq₁, hq₂⟩
  | call p args =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | call h₁ => cases h₂ with | call h₂ =>
      refine .call fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hp, hpre, hq₁⟩ := h₁ σ hσ.1
      obtain ⟨vs', proc', ha', hp', -, hq₂⟩ := h₂ σ hσ.2
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
      exact ⟨vs, proc, ha, hp, hpre, fun e he => ⟨hq₁ e he, hq₂ e he⟩⟩
  | lcall x p args =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | lcall h₁ => cases h₂ with | lcall h₂ =>
      refine .lcall fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hp, hpre, hq₁⟩ := h₁ σ hσ.1
      obtain ⟨vs', proc', ha', hp', -, hq₂⟩ := h₂ σ hσ.2
      rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
      refine ⟨vs, proc, ha, hp, hpre, fun e he => ?_⟩
      obtain ⟨v, hv, hQ₁⟩ := hq₁ e he
      obtain ⟨v', hv', hQ₂⟩ := hq₂ e he
      rw [hv] at hv'; cases hv'
      exact ⟨v, hv, hQ₁, hQ₂⟩
  | seq c₁ c₂ ih₁ ih₂ =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | seq h₁ k₁ => cases h₂ with | seq h₂ k₂ =>
      refine .seq (weaken (ih₁ h₁ h₂) ?_) (ih₂ k₁ k₂)
      rintro (σ | ⟨mv, σ⟩) ⟨a, b⟩
      · exact ⟨a, b⟩
      · exact ⟨a, b⟩
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | ite hg h₁ k₁ => cases h₂ with | ite _ h₂ k₂ =>
      refine .ite (fun σ hσ => hg σ hσ.1) ?_ ?_
      · exact strengthen (ih₁ h₁ h₂) fun σ hσ => ⟨⟨hσ.1.1, hσ.2⟩, ⟨hσ.1.2, hσ.2⟩⟩
      · exact strengthen (ih₂ k₁ k₂) fun σ hσ => ⟨⟨hσ.1.1, hσ.2⟩, ⟨hσ.1.2, hσ.2⟩⟩
  | whileDo b c ih =>
      intro _ _ _ _ h₁ h₂
      cases h₁ with | whileDo hi₁ hg₁ hb₁ hx₁ => cases h₂ with | whileDo hi₂ _ hb₂ hx₂ =>
      refine .whileDo (I := fun σ => _ ∧ _) (fun σ hσ => ⟨hi₁ σ hσ.1, hi₂ σ hσ.2⟩)
        (fun σ hσ => hg₁ σ hσ.1) ?_ (fun σ hσ hf => ⟨hx₁ σ hσ.1 hf, hx₂ σ hσ.2 hf⟩)
      refine consequence (ih hb₁ hb₂) (fun σ hσ => ⟨⟨hσ.1.1, hσ.2⟩, ⟨hσ.1.2, hσ.2⟩⟩) ?_
      rintro (σ | ⟨mv, σ⟩) ⟨a, b⟩
      · exact ⟨a, b⟩
      · exact ⟨a, b⟩

/-! ## Existential elimination and disjunction -/

/-- Existential elimination: a family of derivations, one per value of
    a logical variable, gives a derivation from the existential. -/
theorem exists_elim {α : Sort u} {c : Cmd} :
    ∀ {P : α → Assn} {Q : Exit → Prop},
      (∀ x, HoareP F Γ (P x) c Q) → HoareP F Γ (fun σ => ∃ x, P x σ) c Q := by
  induction c with
  | skip =>
      intro P Q h
      refine .skip fun σ ⟨x, hx⟩ => ?_
      cases h x with | skip h => exact h σ hx
  | lassign x e =>
      intro P Q h
      refine .lassign fun σ ⟨y, hy⟩ => ?_
      cases h y with | lassign h => exact h σ hy
  | gassign x e =>
      intro P Q h
      refine .gassign fun σ ⟨y, hy⟩ => ?_
      cases h y with | gassign h => exact h σ hy
  | store ga idx val =>
      intro P Q h
      refine .store fun σ ⟨y, hy⟩ => ?_
      cases h y with | store h => exact h σ hy
  | havocL x =>
      intro P Q h
      refine .havocL fun σ ⟨y, hy⟩ => ?_
      cases h y with | havocL h => exact h σ hy
  | havocG x =>
      intro P Q h
      refine .havocG fun σ ⟨y, hy⟩ => ?_
      cases h y with | havocG h => exact h σ hy
  | assert b =>
      intro P Q h
      refine .assert fun σ ⟨y, hy⟩ => ?_
      cases h y with | assert h => exact h σ hy
  | assume b =>
      intro P Q h
      refine .assume fun σ ⟨y, hy⟩ => ?_
      cases h y with | assume h => exact h σ hy
  | ret =>
      intro P Q h
      refine .ret fun σ ⟨y, hy⟩ => ?_
      cases h y with | ret h => exact h σ hy
  | retv e =>
      intro P Q h
      refine .retv fun σ ⟨y, hy⟩ => ?_
      cases h y with | retv h => exact h σ hy
  | call p args =>
      intro P Q h
      refine .call fun σ ⟨y, hy⟩ => ?_
      cases h y with | call h => exact h σ hy
  | lcall x p args =>
      intro P Q h
      refine .lcall fun σ ⟨y, hy⟩ => ?_
      cases h y with | lcall h => exact h σ hy
  | seq c₁ c₂ ih₁ ih₂ =>
      intro P Q h
      have hx : ∀ x, ∃ R, HoareP F Γ (P x) c₁ (SeqPost R Q) ∧ HoareP F Γ R c₂ Q :=
        fun x => by cases h x with | seq h₁ h₂ => exact ⟨_, h₁, h₂⟩
      obtain ⟨R, hR⟩ := Classical.axiomOfChoice hx
      refine .seq (R := fun σ => ∃ x, R x σ) (ih₁ fun x => weaken (hR x).1 ?_)
        (ih₂ fun x => (hR x).2)
      exact SeqPost.mono (fun σ h => ⟨x, h⟩) fun _ h => h
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro P Q h
      have hx : ∀ x, (∀ σ, P x σ → ∃ bv, evalBExpr b σ = .ok bv) ∧
          HoareP F Γ (fun σ => P x σ ∧ evalBExpr b σ = .ok true) c₁ Q ∧
          HoareP F Γ (fun σ => P x σ ∧ evalBExpr b σ = .ok false) c₂ Q :=
        fun x => by cases h x with | ite hg h₁ h₂ => exact ⟨hg, h₁, h₂⟩
      refine .ite (fun σ ⟨x, hσ⟩ => (hx x).1 σ hσ) ?_ ?_
      · exact strengthen (ih₁ fun x => (hx x).2.1) fun σ ⟨⟨x, h⟩, hb⟩ => ⟨x, h, hb⟩
      · exact strengthen (ih₂ fun x => (hx x).2.2) fun σ ⟨⟨x, h⟩, hb⟩ => ⟨x, h, hb⟩
  | whileDo b c ih =>
      intro P Q h
      have hx : ∀ x, ∃ I : Assn, (∀ σ, P x σ → I σ) ∧
          (∀ σ, I σ → ∃ bv, evalBExpr b σ = .ok bv) ∧
          HoareP F Γ (fun σ => I σ ∧ evalBExpr b σ = .ok true) c (LoopPost I Q) ∧
          (∀ σ, I σ → evalBExpr b σ = .ok false → Q (.ok σ)) :=
        fun x => by cases h x with | whileDo hi hg hb hexit => exact ⟨_, hi, hg, hb, hexit⟩
      obtain ⟨I, hI⟩ := Classical.axiomOfChoice hx
      refine .whileDo (I := fun σ => ∃ x, I x σ) (fun σ ⟨x, hσ⟩ => ⟨x, (hI x).1 σ hσ⟩)
        (fun σ ⟨x, hσ⟩ => (hI x).2.1 σ hσ) ?_ (fun σ ⟨x, hσ⟩ hf => (hI x).2.2.2 σ hσ hf)
      refine strengthen (P := fun σ => ∃ x, I x σ ∧ evalBExpr b σ = .ok true)
        (ih fun x => weaken (hI x).2.2.1 ?_) fun σ ⟨⟨x, h⟩, hb⟩ => ⟨x, h, hb⟩
      exact SeqPost.mono (fun σ h => ⟨x, h⟩) fun _ h => h

/-- The disjunction rule. -/
theorem disj {P₁ P₂ : Assn} {c : Cmd} {Q : Exit → Prop}
    (h₁ : HoareP F Γ P₁ c Q) (h₂ : HoareP F Γ P₂ c Q) :
    HoareP F Γ (fun σ => P₁ σ ∨ P₂ σ) c Q := by
  refine strengthen (exists_elim (P := fun b : Bool => if b then P₁ else P₂)
    fun b => ?_) fun σ hσ => ?_
  · cases b
    · exact h₂
    · exact h₁
  · rcases hσ with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

/-- Every command is derivable from a false precondition. -/
theorem pre_false {c : Cmd} {Q : Exit → Prop} : HoareP F Γ (fun _ => False) c Q :=
  strengthen (exists_elim (P := fun (x : Empty) _ => nomatch x) fun x => nomatch x)
    fun _ h => h.elim

/-! ## Rule shapes -/

/-- Sequencing when the first command does not return. -/
theorem seq_ok {P R : Assn} {c₁ c₂ : Cmd} {Q : Exit → Prop}
    (h₁ : HoareP F Γ P c₁ (OkPost R)) (h₂ : HoareP F Γ R c₂ Q) :
    HoareP F Γ P (.seq c₁ c₂) Q := by
  refine .seq (weaken h₁ ?_) h₂
  rintro (σ | ⟨mv, σ⟩) h
  · exact h
  · exact h.elim

/-- The invariant rule (partial correctness, no variant), with the guard
    and the exit condition in one premise. -/
theorem while_inv {P : Assn} {b : BExpr} {c : Cmd} {Q : Exit → Prop} (I : Assn)
    (hinit : ∀ σ, P σ → I σ)
    (hstep : ∀ σ, I σ → ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = false → Q (.ok σ)))
    (hbody : HoareP F Γ (fun σ => I σ ∧ evalBExpr b σ = .ok true) c (LoopPost I Q)) :
    HoareP F Γ P (.whileDo b c) Q := by
  refine .whileDo hinit (fun σ hI => ?_) hbody fun σ hI hf => ?_
  · obtain ⟨bv, hb, -⟩ := hstep σ hI
    exact ⟨bv, hb⟩
  · obtain ⟨bv, hb, hq⟩ := hstep σ hI
    rw [hf] at hb; cases hb
    exact hq rfl

/-- The conditional rule with the guard's value in the premise. -/
theorem ite_bv {P : Assn} {b : BExpr} {c₁ c₂ : Cmd} {Q : Exit → Prop}
    (hg : ∀ σ, P σ → ∃ bv, evalBExpr b σ = .ok bv)
    (h₁ : HoareP F Γ (fun σ => P σ ∧ evalBExpr b σ = .ok true) c₁ Q)
    (h₂ : HoareP F Γ (fun σ => P σ ∧ evalBExpr b σ = .ok false) c₂ Q) :
    HoareP F Γ P (.ite b c₁ c₂) Q :=
  .ite hg h₁ h₂

/-- Regrouping a sequence to the left. -/
theorem seq_assoc {P : Assn} {c₁ c₂ c₃ : Cmd} {Q : Exit → Prop}
    (h : HoareP F Γ P (.seq c₁ (.seq c₂ c₃)) Q) : HoareP F Γ P (.seq (.seq c₁ c₂) c₃) Q := by
  obtain ⟨R, h₁, h₂₃⟩ := inv_seq h
  obtain ⟨R', h₂, h₃⟩ := inv_seq h₂₃
  refine .seq (.seq (weaken h₁ ?_) h₂) h₃
  rintro (σ | ⟨mv, σ⟩) h <;> exact h

/-- Regrouping a sequence to the right. -/
theorem seq_assoc' {P : Assn} {c₁ c₂ c₃ : Cmd} {Q : Exit → Prop}
    (h : HoareP F Γ P (.seq (.seq c₁ c₂) c₃) Q) : HoareP F Γ P (.seq c₁ (.seq c₂ c₃)) Q := by
  obtain ⟨R, h₁₂, h₃⟩ := inv_seq h
  obtain ⟨R', h₁, h₂⟩ := inv_seq h₁₂
  refine .seq (weaken h₁ ?_) (.seq h₂ h₃)
  rintro (σ | ⟨mv, σ⟩) h <;> exact h

/-- Unfolding a loop once: a derivation of its first iteration as a
    conditional gives one of the loop (a special first iteration, or a
    loop that runs a known number of times). -/
theorem while_unfold {P : Assn} {b : BExpr} {c : Cmd} {Q : Exit → Prop}
    (h : HoareP F Γ P (.ite b (.seq c (.whileDo b c)) .skip) Q) :
    HoareP F Γ P (.whileDo b c) Q := by
  obtain ⟨hg, ht, hf⟩ := inv_ite h
  obtain ⟨R, hc, hw⟩ := inv_seq ht
  obtain ⟨I, hRI, hgI, hbody, hexit⟩ := inv_whileDo hw
  have hskip := inv_skip hf
  refine .whileDo (I := fun σ => P σ ∨ I σ) (fun _ h => .inl h) ?_ ?_ ?_
  · rintro σ (h | h)
    · exact hg σ h
    · exact hgI σ h
  · refine strengthen (disj (P₁ := fun σ => P σ ∧ evalBExpr b σ = .ok true)
      (P₂ := fun σ => I σ ∧ evalBExpr b σ = .ok true) ?_ ?_) ?_
    · exact weaken hc (SeqPost.mono (fun σ h => .inr (hRI σ h)) fun _ h => h)
    · exact weaken hbody (SeqPost.mono (fun _ h => .inr h) fun _ h => h)
    · rintro σ ⟨h | h, hb⟩
      · exact .inl ⟨h, hb⟩
      · exact .inr ⟨h, hb⟩
  · rintro σ (h | h) hb
    · exact hskip σ ⟨h, hb⟩
    · exact hexit σ h hb

/-! ## Contract tables from lists of `Contract`s

The table of a list of `Contract`s is `specContracts F specs`
(`LHL/Logic/Tables.lean`, shared with `LHL/Wp`): a listed procedure is
called with the declared number of arguments and its precondition; an
unlisted one cannot be called. -/

/-- The contract table of a list of `Contract`s is valid when each
    specified procedure exists and its body is derivable, under that
    table, from each admitted entry state.  Bodies may call each other
    and themselves. -/
theorem specContracts_valid {specs : List (PName × Contract)}
    (hbodies : ∀ p s, specOf specs p = some s → ∃ proc, F p = some proc ∧
      ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
        HoareP F (specContracts F specs) (fun σ => σ = calleeEntry i.1 proc i.2)
          proc.body (s.post i)) :
    Valid F (specContracts F specs) := by
  intro p proc i hp hpre
  cases hs : specOf specs p with
  | none => rw [specContracts_none hs] at hpre; exact hpre.elim
  | some s =>
      rw [specContracts_of hs] at hpre ⊢
      obtain ⟨proc', hp', hbody⟩ := hbodies p s hs
      rw [hp] at hp'; cases hp'
      exact hbody i (hpre.1 proc hp) hpre.2

/-! ## Calls through a `Contract` -/

/-- A void call of a specified procedure, through its `Contract`. -/
theorem call_spec {specs : List (PName × Contract)} {p : PName} {s : Contract}
    {args : List Expr} {P : Assn} {Q : Exit → Prop} (hs : specOf specs p = some s)
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ s.pre (σ.glob, vs) ∧
      ∀ e, s.post (σ.glob, vs) e → Q (.ok (afterCall σ e))) :
    HoareP F (specContracts F specs) P (.call p args) Q := by
  refine .call fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  refine ⟨vs, proc, ha, hp, ?_, ?_⟩
  · exact specContracts_pre hs hp hlen hpre
  · rw [specContracts_post hs]; exact hpost

/-- `x := p(…)` for a specified procedure, through its `Contract`. -/
theorem lcall_spec {specs : List (PName × Contract)} {x : Var} {p : PName}
    {s : Contract} {args : List Expr} {P : Assn} {Q : Exit → Prop}
    (hs : specOf specs p = some s)
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ s.pre (σ.glob, vs) ∧
      ∀ e, s.post (σ.glob, vs) e → ∃ v, e.retVal = some v ∧ Q (.ok (afterLCall σ x v e))) :
    HoareP F (specContracts F specs) P (.lcall x p args) Q := by
  refine .lcall fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  refine ⟨vs, proc, ha, hp, ?_, ?_⟩
  · exact specContracts_pre hs hp hlen hpre
  · rw [specContracts_post hs]; exact hpost

/-- `x := p(…)` for a procedure specified with `Contract.returning`: the
    postcondition is assumed of the returned value and final globals. -/
theorem lcall_returning {specs : List (PName × Contract)} {x : Var} {p : PName}
    {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop}
    {args : List Expr} {P : Assn} {Q : Exit → Prop}
    (hs : specOf specs p = some (.returning pre post))
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ v γ', post (σ.glob, vs) v γ' → Q (.ok { glob := γ', loc := upd σ.loc x v })) :
    HoareP F (specContracts F specs) P (.lcall x p args) Q := by
  refine lcall_spec hs fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  refine ⟨vs, proc, ha, hp, hlen, hpre, ?_⟩
  rintro (σ' | ⟨_ | v, σ'⟩) he
  · exact he.elim
  · exact he.elim
  · exact ⟨v, rfl, hpost v σ'.glob he⟩

/-- A call, discarding the value, of a procedure specified with
    `Contract.returning`. -/
theorem call_returning {specs : List (PName × Contract)} {p : PName}
    {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop}
    {args : List Expr} {P : Assn} {Q : Exit → Prop}
    (hs : specOf specs p = some (.returning pre post))
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ v γ', post (σ.glob, vs) v γ' → Q (.ok { glob := γ', loc := σ.loc })) :
    HoareP F (specContracts F specs) P (.call p args) Q := by
  refine call_spec hs fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  refine ⟨vs, proc, ha, hp, hlen, hpre, ?_⟩
  rintro (σ' | ⟨_ | v, σ'⟩) he
  · exact he.elim
  · exact he.elim
  · exact hpost v σ'.glob he

/-- A void call of a procedure specified with `Contract.void`. -/
theorem call_void {specs : List (PName × Contract)} {p : PName}
    {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop}
    {args : List Expr} {P : Assn} {Q : Exit → Prop}
    (hs : specOf specs p = some (.void pre post))
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ γ', post (σ.glob, vs) γ' → Q (.ok { glob := γ', loc := σ.loc })) :
    HoareP F (specContracts F specs) P (.call p args) Q := by
  refine call_spec hs fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  refine ⟨vs, proc, ha, hp, hlen, hpre, ?_⟩
  rintro (σ' | ⟨_ | v, σ'⟩) he
  · exact hpost σ'.glob he
  · exact hpost σ'.glob he
  · exact he.elim



/-! ### Framed contracts

A contract `Contract.framed vars arrs c` (`LHL/Logic/Tables.lean`) adds
to `c`'s postcondition that every global scalar outside `vars` and every
array outside `arrs` ends as the call found it.  The rules below hand
that frame to the continuation as two hypotheses. -/

/-- A void call through a framed contract. -/
theorem call_framed {specs : List (PName × Contract)} {p : PName} {vars : List GVar}
    {arrs : List GAVar} {c : Contract} {args : List Expr} {P : Assn} {Q : Exit → Prop}
    (hs : specOf specs p = some (c.framed vars arrs))
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ c.pre (σ.glob, vs) ∧
      ∀ e, c.post (σ.glob, vs) e →
        (∀ g, g ∉ vars → e.state.glob.vars g = σ.glob.vars g) →
        (∀ a, a ∉ arrs → e.state.glob.arrs a = σ.glob.arrs a) →
        Q (.ok (afterCall σ e))) :
    HoareP F (specContracts F specs) P (.call p args) Q := by
  refine call_spec hs fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  exact ⟨vs, proc, ha, hp, hlen, hpre, fun e he => hpost e he.1 he.2.1 he.2.2⟩

/-- `x := p(…)` through a framed contract. -/
theorem lcall_framed {specs : List (PName × Contract)} {x : Var} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {c : Contract} {args : List Expr} {P : Assn}
    {Q : Exit → Prop} (hs : specOf specs p = some (c.framed vars arrs))
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ c.pre (σ.glob, vs) ∧
      ∀ e, c.post (σ.glob, vs) e →
        (∀ g, g ∉ vars → e.state.glob.vars g = σ.glob.vars g) →
        (∀ a, a ∉ arrs → e.state.glob.arrs a = σ.glob.arrs a) →
        ∃ v, e.retVal = some v ∧ Q (.ok (afterLCall σ x v e))) :
    HoareP F (specContracts F specs) P (.lcall x p args) Q := by
  refine lcall_spec hs fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  exact ⟨vs, proc, ha, hp, hlen, hpre, fun e he => hpost e he.1 he.2.1 he.2.2⟩

/-- `x := p(…)` through a framed `Contract.returning`: the postcondition
    and the frame, of the returned value and the final globals. -/
theorem lcall_returning_framed {specs : List (PName × Contract)} {x : Var} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr} {P : Assn}
    {Q : Exit → Prop} (hs : specOf specs p = some ((Contract.returning pre post).framed vars arrs))
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ v γ', post (σ.glob, vs) v γ' →
        (∀ g, g ∉ vars → γ'.vars g = σ.glob.vars g) →
        (∀ a, a ∉ arrs → γ'.arrs a = σ.glob.arrs a) →
        Q (.ok { glob := γ', loc := upd σ.loc x v })) :
    HoareP F (specContracts F specs) P (.lcall x p args) Q := by
  refine lcall_framed hs fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  refine ⟨vs, proc, ha, hp, hlen, hpre, ?_⟩
  rintro (σ' | ⟨_ | v, σ'⟩) he hv ha'
  · exact he.elim
  · exact he.elim
  · exact ⟨v, rfl, hpost v σ'.glob he hv ha'⟩

/-- A void call through a framed `Contract.void`. -/
theorem call_void_framed {specs : List (PName × Contract)} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {args : List Expr} {P : Assn}
    {Q : Exit → Prop} (hs : specOf specs p = some ((Contract.void pre post).framed vars arrs))
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ γ', post (σ.glob, vs) γ' →
        (∀ g, g ∉ vars → γ'.vars g = σ.glob.vars g) →
        (∀ a, a ∉ arrs → γ'.arrs a = σ.glob.arrs a) →
        Q (.ok { glob := γ', loc := σ.loc })) :
    HoareP F (specContracts F specs) P (.call p args) Q := by
  refine call_framed hs fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  refine ⟨vs, proc, ha, hp, hlen, hpre, ?_⟩
  rintro (σ' | ⟨_ | v, σ'⟩) he hv ha'
  · exact hpost σ'.glob he hv ha'
  · exact hpost σ'.glob he hv ha'
  · exact he.elim

/-- A call, discarding the value, through a framed `Contract.returning`. -/
theorem call_returning_framed {specs : List (PName × Contract)} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr} {P : Assn}
    {Q : Exit → Prop} (hs : specOf specs p = some ((Contract.returning pre post).framed vars arrs))
    (h : ∀ σ, P σ → ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ v γ', post (σ.glob, vs) v γ' →
        (∀ g, g ∉ vars → γ'.vars g = σ.glob.vars g) →
        (∀ a, a ∉ arrs → γ'.arrs a = σ.glob.arrs a) →
        Q (.ok { glob := γ', loc := σ.loc })) :
    HoareP F (specContracts F specs) P (.call p args) Q := by
  refine call_framed hs fun σ hσ => ?_
  obtain ⟨vs, proc, ha, hp, hlen, hpre, hpost⟩ := h σ hσ
  refine ⟨vs, proc, ha, hp, hlen, hpre, ?_⟩
  rintro (σ' | ⟨_ | v, σ'⟩) he hv ha'
  · exact he.elim
  · exact he.elim
  · exact hpost v σ'.glob he hv ha'

/-! ## More structural rules -/

/-- Consequence on the postcondition, one exit kind at a time. -/
theorem weaken_exits {P : Assn} {c : Cmd} {Q Q' : Exit → Prop} (h : HoareP F Γ P c Q)
    (hok : ∀ σ, Q (.ok σ) → Q' (.ok σ)) (hret : ∀ mv σ, Q (.ret mv σ) → Q' (.ret mv σ)) :
    HoareP F Γ P c Q' :=
  weaken h fun e => match e with
    | .ok σ => hok σ
    | .ret mv σ => hret mv σ

/-- Intersection: derivations for every index give one for "every
    index".  `conj` is the two-index case.  Evaluation and the procedure
    table are deterministic, so the derivations agree on values. -/
theorem forall_pre {ι : Sort u} [Nonempty ι] {c : Cmd} :
    ∀ {P : ι → Assn} {Q : ι → Exit → Prop},
      (∀ i, HoareP F Γ (P i) c (Q i)) →
      HoareP F Γ (fun σ => ∀ i, P i σ) c (fun e => ∀ i, Q i e) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  induction c with
  | skip =>
      intro P Q h
      exact .skip fun σ hσ i => inv_skip (h i) σ (hσ i)
  | lassign x e =>
      intro P Q h
      refine .lassign fun σ hσ => ?_
      obtain ⟨v, he, -⟩ := inv_lassign (h i₀) σ (hσ i₀)
      refine ⟨v, he, fun i => ?_⟩
      obtain ⟨v', he', hq⟩ := inv_lassign (h i) σ (hσ i)
      rw [he] at he'; cases he'; exact hq
  | gassign x e =>
      intro P Q h
      refine .gassign fun σ hσ => ?_
      obtain ⟨v, he, -⟩ := inv_gassign (h i₀) σ (hσ i₀)
      refine ⟨v, he, fun i => ?_⟩
      obtain ⟨v', he', hq⟩ := inv_gassign (h i) σ (hσ i)
      rw [he] at he'; cases he'; exact hq
  | store ga idx val =>
      intro P Q h
      refine .store fun σ hσ => ?_
      obtain ⟨n, v, hn, hv, h0, hlt, -⟩ := inv_store (h i₀) σ (hσ i₀)
      refine ⟨n, v, hn, hv, h0, hlt, fun i => ?_⟩
      obtain ⟨n', v', hn', hv', -, -, hq⟩ := inv_store (h i) σ (hσ i)
      rw [hn] at hn'; cases hn'; rw [hv] at hv'; cases hv'; exact hq
  | havocL x =>
      intro P Q h
      exact .havocL fun σ hσ v i => inv_havocL (h i) σ (hσ i) v
  | havocG x =>
      intro P Q h
      exact .havocG fun σ hσ v i => inv_havocG (h i) σ (hσ i) v
  | assert b =>
      intro P Q h
      exact .assert fun σ hσ =>
        ⟨(inv_assert (h i₀) σ (hσ i₀)).1, fun i => (inv_assert (h i) σ (hσ i)).2⟩
  | assume b =>
      intro P Q h
      refine .assume fun σ hσ => ?_
      obtain ⟨bv, hb, -⟩ := inv_assume (h i₀) σ (hσ i₀)
      refine ⟨bv, hb, fun ht i => ?_⟩
      obtain ⟨bv', hb', hq⟩ := inv_assume (h i) σ (hσ i)
      rw [hb] at hb'; cases hb'; exact hq ht
  | ret =>
      intro P Q h
      exact .ret fun σ hσ i => inv_ret (h i) σ (hσ i)
  | retv e =>
      intro P Q h
      refine .retv fun σ hσ => ?_
      obtain ⟨v, he, -⟩ := inv_retv (h i₀) σ (hσ i₀)
      refine ⟨v, he, fun i => ?_⟩
      obtain ⟨v', he', hq⟩ := inv_retv (h i) σ (hσ i)
      rw [he] at he'; cases he'; exact hq
  | call p args =>
      intro P Q h
      refine .call fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hp, hpre, -⟩ := inv_call (h i₀) σ (hσ i₀)
      refine ⟨vs, proc, ha, hp, hpre, fun e he i => ?_⟩
      obtain ⟨vs', proc', ha', hp', -, hq⟩ := inv_call (h i) σ (hσ i)
      rw [ha] at ha'; cases ha'
      exact hq e he
  | lcall x p args =>
      intro P Q h
      refine .lcall fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hp, hpre, hq₀⟩ := inv_lcall (h i₀) σ (hσ i₀)
      refine ⟨vs, proc, ha, hp, hpre, fun e he => ?_⟩
      obtain ⟨v, hv, -⟩ := hq₀ e he
      refine ⟨v, hv, fun i => ?_⟩
      obtain ⟨vs', proc', ha', hp', -, hq⟩ := inv_lcall (h i) σ (hσ i)
      rw [ha] at ha'; cases ha'
      obtain ⟨v', hv', hQ⟩ := hq e he
      rw [hv] at hv'; cases hv'; exact hQ
  | seq c₁ c₂ ih₁ ih₂ =>
      intro P Q h
      obtain ⟨R, hR⟩ := Classical.axiomOfChoice fun i => inv_seq (h i)
      refine .seq (R := fun σ => ∀ i, R i σ) (weaken (ih₁ fun i => (hR i).1) ?_)
        (ih₂ fun i => (hR i).2)
      rintro (σ | ⟨mv, σ⟩) h <;> exact h
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro P Q h
      refine .ite (fun σ hσ => (inv_ite (h i₀)).1 σ (hσ i₀)) ?_ ?_
      · exact strengthen (ih₁ fun i => (inv_ite (h i)).2.1) fun σ hσ i => ⟨hσ.1 i, hσ.2⟩
      · exact strengthen (ih₂ fun i => (inv_ite (h i)).2.2) fun σ hσ i => ⟨hσ.1 i, hσ.2⟩
  | whileDo b c ih =>
      intro P Q h
      obtain ⟨I, hI⟩ := Classical.axiomOfChoice fun i => inv_whileDo (h i)
      refine .whileDo (I := fun σ => ∀ i, I i σ) (fun σ hσ i => (hI i).1 σ (hσ i))
        (fun σ hσ => (hI i₀).2.1 σ (hσ i₀)) ?_ (fun σ hσ hf i => (hI i).2.2.2 σ (hσ i) hf)
      refine consequence (ih fun i => (hI i).2.2.1) (fun σ hσ i => ⟨hσ.1 i, hσ.2⟩) ?_
      rintro (σ | ⟨mv, σ⟩) h <;> exact h

/-- One state at a time: a derivation from each state the precondition
    admits, the precondition being that state alone, gives one from the
    precondition. -/
theorem pointwise {P : Assn} {c : Cmd} {Q : Exit → Prop}
    (h : ∀ σ₀, P σ₀ → HoareP F Γ (fun σ => σ = σ₀) c Q) : HoareP F Γ P c Q :=
  strengthen (exists_elim (P := fun (s : {σ // P σ}) σ => σ = s.1) fun s => h s.1 s.2)
    fun σ hσ => ⟨⟨σ, hσ⟩, rfl⟩

/-- A conditional whose guard the precondition settles to `true`: only
    the taken branch is derived. -/
theorem ite_of_true {P : Assn} {b : BExpr} {c₁ c₂ : Cmd} {Q : Exit → Prop}
    (hb : ∀ σ, P σ → evalBExpr b σ = .ok true) (h : HoareP F Γ P c₁ Q) :
    HoareP F Γ P (.ite b c₁ c₂) Q :=
  .ite (fun σ hσ => ⟨true, hb σ hσ⟩) (strengthen h fun _ h => h.1)
    (strengthen pre_false fun σ ⟨hσ, hf⟩ => by rw [hb σ hσ] at hf; cases hf)

/-- A conditional whose guard the precondition settles to `false`. -/
theorem ite_of_false {P : Assn} {b : BExpr} {c₁ c₂ : Cmd} {Q : Exit → Prop}
    (hb : ∀ σ, P σ → evalBExpr b σ = .ok false) (h : HoareP F Γ P c₂ Q) :
    HoareP F Γ P (.ite b c₁ c₂) Q :=
  .ite (fun σ hσ => ⟨false, hb σ hσ⟩)
    (strengthen pre_false fun σ ⟨hσ, ht⟩ => by rw [hb σ hσ] at ht; cases ht)
    (strengthen h fun _ h => h.1)

/-! ## The frame rule

`writesLocal c x` (`writesGVar`, `writesArr`) says whether `c` may change
the local `x` (the global, the array).  A call may change every global
and array (the callee's final globals come back) but no local of the
caller other than the target of `x := p(…)`.  `Agree c σ τ`: `τ` agrees
with `σ` on everything `c` does not write. -/

/-- Whether `c` may write the local `x`. -/
def writesLocal : Cmd → Var → Bool
  | .lassign y _, x | .havocL y, x | .lcall y _ _, x => decide (y = x)
  | .seq c₁ c₂, x | .ite _ c₁ c₂, x => writesLocal c₁ x || writesLocal c₂ x
  | .whileDo _ c, x => writesLocal c x
  | _, _ => false

/-- Whether `c` may write the global scalar `gx`. -/
def writesGVar : Cmd → GVar → Bool
  | .gassign gy _, gx | .havocG gy, gx => decide (gy = gx)
  | .call _ _, _ | .lcall _ _ _, _ => true
  | .seq c₁ c₂, gx | .ite _ c₁ c₂, gx => writesGVar c₁ gx || writesGVar c₂ gx
  | .whileDo _ c, gx => writesGVar c gx
  | _, _ => false

/-- Whether `c` may write the global array `ga`. -/
def writesArr : Cmd → GAVar → Bool
  | .store gb _ _, ga => decide (gb = ga)
  | .call _ _, _ | .lcall _ _ _, _ => true
  | .seq c₁ c₂, ga | .ite _ c₁ c₂, ga => writesArr c₁ ga || writesArr c₂ ga
  | .whileDo _ c, ga => writesArr c ga
  | _, _ => false

/-- `τ` agrees with `σ` on everything `c` does not write. -/
def Agree (c : Cmd) (σ τ : State) : Prop :=
  (∀ x, writesLocal c x = false → τ.loc x = σ.loc x) ∧
  (∀ gx, writesGVar c gx = false → τ.glob.vars gx = σ.glob.vars gx) ∧
  (∀ ga, writesArr c ga = false → τ.glob.arrs ga = σ.glob.arrs ga)

theorem Agree.refl (c : Cmd) (σ : State) : Agree c σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Agree.trans {c : Cmd} {σ τ ρ : State} (h₁ : Agree c σ τ) (h₂ : Agree c τ ρ) :
    Agree c σ ρ :=
  ⟨fun x hx => (h₂.1 x hx).trans (h₁.1 x hx), fun x hx => (h₂.2.1 x hx).trans (h₁.2.1 x hx),
    fun x hx => (h₂.2.2 x hx).trans (h₁.2.2 x hx)⟩

/-- Agreement for `c` gives agreement for any `c'` writing at least what
    `c` writes. -/
theorem Agree.mono {c c' : Cmd} {σ τ : State} (h : Agree c σ τ)
    (hl : ∀ x, writesLocal c' x = false → writesLocal c x = false)
    (hg : ∀ x, writesGVar c' x = false → writesGVar c x = false)
    (ha : ∀ x, writesArr c' x = false → writesArr c x = false) : Agree c' σ τ :=
  ⟨fun x hx => h.1 x (hl x hx), fun x hx => h.2.1 x (hg x hx), fun x hx => h.2.2 x (ha x hx)⟩

theorem Agree.seq_left {c₁ c₂ : Cmd} {σ τ : State} (h : Agree c₁ σ τ) :
    Agree (.seq c₁ c₂) σ τ :=
  h.mono (fun x hx => by simp_all [writesLocal]) (fun x hx => by simp_all [writesGVar])
    (fun x hx => by simp_all [writesArr])

theorem Agree.seq_right {c₁ c₂ : Cmd} {σ τ : State} (h : Agree c₂ σ τ) :
    Agree (.seq c₁ c₂) σ τ :=
  h.mono (fun x hx => by simp_all [writesLocal]) (fun x hx => by simp_all [writesGVar])
    (fun x hx => by simp_all [writesArr])

theorem Agree.ite_left {b : BExpr} {c₁ c₂ : Cmd} {σ τ : State} (h : Agree c₁ σ τ) :
    Agree (.ite b c₁ c₂) σ τ :=
  h.mono (fun x hx => by simp_all [writesLocal]) (fun x hx => by simp_all [writesGVar])
    (fun x hx => by simp_all [writesArr])

theorem Agree.ite_right {b : BExpr} {c₁ c₂ : Cmd} {σ τ : State} (h : Agree c₂ σ τ) :
    Agree (.ite b c₁ c₂) σ τ :=
  h.mono (fun x hx => by simp_all [writesLocal]) (fun x hx => by simp_all [writesGVar])
    (fun x hx => by simp_all [writesArr])

/-- The frame rule: change both assertions, keeping what the
    precondition said of the state the command leaves alone.  Holds for
    every exit, falling through or returning. -/
theorem frame {P : Assn} {c : Cmd} {Q : Exit → Prop} (h : HoareP F Γ P c Q) :
    ∀ {P' : Assn} {Q' : Exit → Prop}, (∀ σ, P' σ → P σ) →
      (∀ σ e, P' σ → Q e → Agree c σ e.state → Q' e) → HoareP F Γ P' c Q' := by
  induction h with
  | skip h =>
      intro P' Q' hp hq
      exact .skip fun σ hσ => hq σ _ hσ (h σ (hp σ hσ)) (.refl _ _)
  | @lassign x e P Q h =>
      intro P' Q' hp hq
      refine .lassign fun σ hσ => ?_
      obtain ⟨v, he, hQ⟩ := h σ (hp σ hσ)
      refine ⟨v, he, hq σ _ hσ hQ ⟨fun y hy => ?_, fun _ _ => rfl, fun _ _ => rfl⟩⟩
      simp only [writesLocal, decide_eq_false_iff_not] at hy
      hoare_simp [Ne.symm hy]
  | @gassign gx e P Q h =>
      intro P' Q' hp hq
      refine .gassign fun σ hσ => ?_
      obtain ⟨v, he, hQ⟩ := h σ (hp σ hσ)
      refine ⟨v, he, hq σ _ hσ hQ ⟨fun _ _ => rfl, fun y hy => ?_, fun _ _ => rfl⟩⟩
      simp only [writesGVar, decide_eq_false_iff_not] at hy
      hoare_simp [Ne.symm hy]
  | @store ga idx val P Q h =>
      intro P' Q' hp hq
      refine .store fun σ hσ => ?_
      obtain ⟨i, v, hi, hv, h0, hlt, hQ⟩ := h σ (hp σ hσ)
      refine ⟨i, v, hi, hv, h0, hlt,
        hq σ _ hσ hQ ⟨fun _ _ => rfl, fun _ _ => rfl, fun y hy => ?_⟩⟩
      simp only [writesArr, decide_eq_false_iff_not] at hy
      hoare_simp [Ne.symm hy]
  | @havocL x P Q h =>
      intro P' Q' hp hq
      refine .havocL fun σ hσ v => hq σ _ hσ (h σ (hp σ hσ) v)
        ⟨fun y hy => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      simp only [writesLocal, decide_eq_false_iff_not] at hy
      hoare_simp [Ne.symm hy]
  | @havocG gx P Q h =>
      intro P' Q' hp hq
      refine .havocG fun σ hσ v => hq σ _ hσ (h σ (hp σ hσ) v)
        ⟨fun _ _ => rfl, fun y hy => ?_, fun _ _ => rfl⟩
      simp only [writesGVar, decide_eq_false_iff_not] at hy
      hoare_simp [Ne.symm hy]
  | assert h =>
      intro P' Q' hp hq
      exact .assert fun σ hσ =>
        ⟨(h σ (hp σ hσ)).1, hq σ _ hσ (h σ (hp σ hσ)).2 (.refl _ _)⟩
  | assume h =>
      intro P' Q' hp hq
      refine .assume fun σ hσ => ?_
      obtain ⟨bv, hb, hQ⟩ := h σ (hp σ hσ)
      exact ⟨bv, hb, fun ht => hq σ _ hσ (hQ ht) (.refl _ _)⟩
  | ret h =>
      intro P' Q' hp hq
      exact .ret fun σ hσ => hq σ _ hσ (h σ (hp σ hσ)) (.refl _ _)
  | retv h =>
      intro P' Q' hp hq
      refine .retv fun σ hσ => ?_
      obtain ⟨v, he, hQ⟩ := h σ (hp σ hσ)
      exact ⟨v, he, hq σ _ hσ hQ (.refl _ _)⟩
  | call h =>
      intro P' Q' hp hq
      refine .call fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hf, hpre, hpost⟩ := h σ (hp σ hσ)
      refine ⟨vs, proc, ha, hf, hpre, fun e he => hq σ _ hσ (hpost e he) ?_⟩
      exact ⟨fun _ _ => rfl, fun _ hy => by hoare_simp [writesGVar] at hy,
        fun _ hy => by hoare_simp [writesArr] at hy⟩
  | @lcall x p args P Q h =>
      intro P' Q' hp hq
      refine .lcall fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hf, hpre, hpost⟩ := h σ (hp σ hσ)
      refine ⟨vs, proc, ha, hf, hpre, fun e he => ?_⟩
      obtain ⟨v, hv, hQ⟩ := hpost e he
      refine ⟨v, hv, hq σ _ hσ hQ ⟨fun y hy => ?_, fun _ hy => by hoare_simp [writesGVar] at hy,
        fun _ hy => by hoare_simp [writesArr] at hy⟩⟩
      simp only [writesLocal, decide_eq_false_iff_not] at hy
      hoare_simp [afterLCall, Ne.symm hy]
  | @seq c₁ c₂ P R Q _ _ ih₁ ih₂ =>
      intro P' Q' hp hq
      refine .seq (R := fun τ => R τ ∧ ∃ σ, P' σ ∧ Agree c₁ σ τ) (ih₁ hp ?_) (ih₂ (fun _ h => h.1) ?_)
      · rintro σ (τ | ⟨mv, τ⟩) hσ hQ hag
        · exact ⟨hQ, σ, hσ, hag⟩
        · exact hq σ _ hσ hQ hag.seq_left
      · rintro τ e ⟨-, σ, hσ, hag₁⟩ hQ hag₂
        refine hq σ e hσ hQ ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
        · simp only [writesLocal, Bool.or_eq_false_iff] at hx
          rw [hag₂.1 x hx.2, hag₁.1 x hx.1]
        · simp only [writesGVar, Bool.or_eq_false_iff] at hx
          rw [hag₂.2.1 x hx.2, hag₁.2.1 x hx.1]
        · simp only [writesArr, Bool.or_eq_false_iff] at hx
          rw [hag₂.2.2 x hx.2, hag₁.2.2 x hx.1]
  | ite hg _ _ ih₁ ih₂ =>
      intro P' Q' hp hq
      refine .ite (fun σ hσ => hg σ (hp σ hσ)) ?_ ?_
      · exact ih₁ (fun σ h => ⟨hp σ h.1, h.2⟩) fun σ e h hQ hag => hq σ e h.1 hQ hag.ite_left
      · exact ih₂ (fun σ h => ⟨hp σ h.1, h.2⟩) fun σ e h hQ hag => hq σ e h.1 hQ hag.ite_right
  | @whileDo b c P I Q hinit hg _ hexit ih =>
      intro P' Q' hp hq
      refine .whileDo (I := fun τ => I τ ∧ ∃ σ, P' σ ∧ Agree (.whileDo b c) σ τ)
        (fun σ h => ⟨hinit σ (hp σ h), σ, h, .refl _ _⟩) (fun σ h => hg σ h.1)
        (ih (fun σ h => ⟨h.1.1, h.2⟩) ?_) ?_
      · rintro τ (τ' | ⟨mv, τ'⟩) ⟨⟨-, σ, hσ, hag₀⟩, -⟩ hQ hag
        · exact ⟨hQ, σ, hσ, hag₀.trans hag⟩
        · exact hq σ _ hσ hQ (hag₀.trans hag)
      · rintro τ ⟨hI, σ, hσ, hag⟩ hf
        exact hq σ _ hσ (hexit τ hI hf) hag

theorem frame_conj {P R : Assn} {c : Cmd} {Q : Exit → Prop} (h : HoareP F Γ P c Q)
    (hR : ∀ σ τ, Agree c σ τ → R σ → R τ) :
    HoareP F Γ (fun σ => P σ ∧ R σ) c (fun e => Q e ∧ R e.state) :=
  frame h (fun _ h => h.1) fun σ _ hσ hQ hag => ⟨hQ, hR σ _ hag hσ.2⟩

/-- A local the command does not write keeps its value. -/
theorem frame_var {P : Assn} {c : Cmd} {Q : Exit → Prop} (x : Var) (v : Int)
    (h : HoareP F Γ P c Q) (hx : writesLocal c x = false) :
    HoareP F Γ (fun σ => P σ ∧ σ.loc x = v) c (fun e => Q e ∧ e.state.loc x = v) :=
  frame_conj (R := fun σ => σ.loc x = v) h fun _ _ hag hR => by rw [hag.1 x hx]; exact hR

/-- A global scalar the command does not write keeps its value. -/
theorem frame_gvar {P : Assn} {c : Cmd} {Q : Exit → Prop} (gx : GVar) (v : Int)
    (h : HoareP F Γ P c Q) (hx : writesGVar c gx = false) :
    HoareP F Γ (fun σ => P σ ∧ σ.glob.vars gx = v) c
      (fun e => Q e ∧ e.state.glob.vars gx = v) :=
  frame_conj (R := fun σ => σ.glob.vars gx = v) h fun _ _ hag hR => by
    rw [hag.2.1 gx hx]; exact hR

/-- A global array the command does not write keeps its contents. -/
theorem frame_arr {P : Assn} {c : Cmd} {Q : Exit → Prop} (ga : GAVar) (l : List Int)
    (h : HoareP F Γ P c Q) (hx : writesArr c ga = false) :
    HoareP F Γ (fun σ => P σ ∧ σ.glob.arrs ga = l) c
      (fun e => Q e ∧ e.state.glob.arrs ga = l) :=
  frame_conj (R := fun σ => σ.glob.arrs ga = l) h fun _ _ hag hR => by
    rw [hag.2.2 ga hx]; exact hR

/-- What `Agree` gives for one local, global or array. -/
theorem Agree.loc {c : Cmd} {σ τ : State} (h : Agree c σ τ) {x : Var}
    (hx : writesLocal c x = false) : τ.loc x = σ.loc x := h.1 x hx

theorem Agree.gvar {c : Cmd} {σ τ : State} (h : Agree c σ τ) {gx : GVar}
    (hx : writesGVar c gx = false) : τ.glob.vars gx = σ.glob.vars gx := h.2.1 gx hx

theorem Agree.arr {c : Cmd} {σ τ : State} (h : Agree c σ τ) {ga : GAVar}
    (hx : writesArr c ga = false) : τ.glob.arrs ga = σ.glob.arrs ga := h.2.2 ga hx

/-! ## Loops with their entry state and frame -/

/-- The invariant rule with the loop-entry state and the loop's frame.
    The invariant `I σe` is indexed by the state `σe` the loop starts
    in, and every premise also knows that the current state agrees with
    `σe` on everything the loop does not write (`Agree`): the body need
    only re-establish `I σe`, the frame comes back by itself.  So the
    invariant names values at loop entry (`σe.loc x`) and leaves out the
    locals, globals and arrays the loop leaves alone. -/
theorem while_framed {P : Assn} {b : BExpr} {c : Cmd} {Q : Exit → Prop}
    (I : State → Assn)
    (hinit : ∀ σ, P σ → I σ σ)
    (hstep : ∀ σe σ, P σe → I σe σ → Agree (.whileDo b c) σe σ →
      ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = false → Q (.ok σ)))
    (hbody : ∀ σe, P σe →
      HoareP F Γ (fun σ => (I σe σ ∧ Agree (.whileDo b c) σe σ) ∧ evalBExpr b σ = .ok true) c
        (LoopPost (I σe) Q)) :
    HoareP F Γ P (.whileDo b c) Q := by
  refine pointwise fun σe hσe => ?_
  refine while_inv (fun σ => I σe σ ∧ Agree (.whileDo b c) σe σ)
    (fun σ h => by subst h; exact ⟨hinit σ hσe, .refl _ _⟩)
    (fun σ ⟨hI, hag⟩ => hstep σe σ hσe hI hag) ?_
  refine frame (hbody σe hσe) (fun _ h => h) ?_
  rintro σ (τ | ⟨mv, τ⟩) ⟨⟨-, hag₀⟩, -⟩ hQ hag
  · exact ⟨hQ, hag₀.trans hag⟩
  · exact hQ

/-! ## Expressions without faults

`exprTotal e` holds of an expression that evaluates in every state: no
array read, no division or remainder.  Its value is then `exprVal e σ`,
so an assignment needs no evaluation premise. -/

/-- Whether `e` evaluates without fault in every state. -/
def exprTotal : Expr → Bool
  | .lit _ | .lvar _ | .gvar _ | .bvLit _ _ => true
  | .aread _ _ => false
  | .intBinop .div _ _ | .intBinop .mod _ _ => false
  | .intBinop _ e₁ e₂ => exprTotal e₁ && exprTotal e₂
  | .intUnop _ e | .bvCast _ e | .bvSCast _ e | .bvUnop _ _ e => exprTotal e
  | .bvBinop _ .udiv _ _ | .bvBinop _ .urem _ _
  | .bvBinop _ .sdiv _ _ | .bvBinop _ .srem _ _ => false
  | .bvBinop _ _ e₁ e₂ => exprTotal e₁ && exprTotal e₂

/-- Whether `b` evaluates without fault in every state. -/
def bexprTotal : BExpr → Bool
  | .tt | .ff => true
  | .intCmp _ e₁ e₂ | .bvCmp _ _ e₁ e₂ => exprTotal e₁ && exprTotal e₂
  | .not b => bexprTotal b
  | .and b₁ b₂ | .or b₁ b₂ => bexprTotal b₁ && bexprTotal b₂

/-- The value of `e` in `σ`, `0` if it faults. -/
def exprVal (e : Expr) (σ : State) : Int :=
  match evalExpr e σ with
  | .ok v => v
  | .error _ => 0

/-- The value of `b` in `σ`, `false` if it faults. -/
def bexprVal (b : BExpr) (σ : State) : Bool :=
  match evalBExpr b σ with
  | .ok v => v
  | .error _ => false

theorem evalExpr_total {e : Expr} (h : exprTotal e = true) (σ : State) :
    ∃ v, evalExpr e σ = .ok v := by
  induction e with
  | lit n => exact ⟨n, rfl⟩
  | lvar x => exact ⟨_, rfl⟩
  | gvar gx => exact ⟨_, rfl⟩
  | bvLit w n => exact ⟨_, rfl⟩
  | aread ga idx => hoare_simp [exprTotal] at h
  | intBinop op e₁ e₂ ih₁ ih₂ =>
      cases op <;> simp only [exprTotal, Bool.and_eq_true, Bool.false_eq_true] at h <;>
        (obtain ⟨v₁, h₁⟩ := ih₁ h.1; obtain ⟨v₂, h₂⟩ := ih₂ h.2; hoare_simp [h₁, h₂])
  | intUnop op e ih =>
      obtain ⟨v, hv⟩ := ih h; hoare_simp [hv]
  | bvCast w e ih =>
      obtain ⟨v, hv⟩ := ih h; hoare_simp [hv]
  | bvSCast w e ih =>
      obtain ⟨v, hv⟩ := ih h; hoare_simp [hv]
  | bvUnop w op e ih =>
      obtain ⟨v, hv⟩ := ih h; hoare_simp [hv]
  | bvBinop w op e₁ e₂ ih₁ ih₂ =>
      cases op <;> simp only [exprTotal, Bool.and_eq_true, Bool.false_eq_true] at h <;>
        (obtain ⟨v₁, h₁⟩ := ih₁ h.1; obtain ⟨v₂, h₂⟩ := ih₂ h.2
         hoare_simp [h₁, h₂])

theorem evalBExpr_total {b : BExpr} (h : bexprTotal b = true) (σ : State) :
    ∃ v, evalBExpr b σ = .ok v := by
  induction b with
  | tt => exact ⟨_, rfl⟩
  | ff => exact ⟨_, rfl⟩
  | intCmp op e₁ e₂ =>
      simp only [bexprTotal, Bool.and_eq_true] at h
      obtain ⟨v₁, h₁⟩ := evalExpr_total h.1 σ
      obtain ⟨v₂, h₂⟩ := evalExpr_total h.2 σ
      hoare_simp [h₁, h₂]
  | bvCmp w op e₁ e₂ =>
      simp only [bexprTotal, Bool.and_eq_true] at h
      obtain ⟨v₁, h₁⟩ := evalExpr_total h.1 σ
      obtain ⟨v₂, h₂⟩ := evalExpr_total h.2 σ
      hoare_simp [h₁, h₂]
  | not b ih =>
      obtain ⟨v, hv⟩ := ih h; hoare_simp [hv]
  | and b₁ b₂ ih₁ ih₂ =>
      simp only [bexprTotal, Bool.and_eq_true] at h
      obtain ⟨v₁, h₁⟩ := ih₁ h.1
      obtain ⟨v₂, h₂⟩ := ih₂ h.2
      cases v₁ <;> hoare_simp [h₁, h₂]
  | or b₁ b₂ ih₁ ih₂ =>
      simp only [bexprTotal, Bool.and_eq_true] at h
      obtain ⟨v₁, h₁⟩ := ih₁ h.1
      obtain ⟨v₂, h₂⟩ := ih₂ h.2
      cases v₁ <;> hoare_simp [h₁, h₂]

theorem evalExpr_of_total {e : Expr} (h : exprTotal e = true) (σ : State) :
    evalExpr e σ = .ok (exprVal e σ) := by
  obtain ⟨v, hv⟩ := evalExpr_total h σ
  simp only [exprVal, hv]

theorem evalBExpr_of_total {b : BExpr} (h : bexprTotal b = true) (σ : State) :
    evalBExpr b σ = .ok (bexprVal b σ) := by
  obtain ⟨v, hv⟩ := evalBExpr_total h σ
  simp only [bexprVal, hv]

/-- Assignment of a total expression: no evaluation premise. -/
theorem assign_total {x : Var} {e : Expr} {Q : Exit → Prop} (h : exprTotal e = true) :
    HoareP F Γ (fun σ => Q (.ok (σ.updLocal x (exprVal e σ)))) (.lassign x e) Q :=
  .lassign fun σ hQ => ⟨_, evalExpr_of_total h σ, hQ⟩

/-- Global assignment of a total expression. -/
theorem gassign_total {gx : GVar} {e : Expr} {Q : Exit → Prop} (h : exprTotal e = true) :
    HoareP F Γ (fun σ => Q (.ok (σ.updGVar gx (exprVal e σ)))) (.gassign gx e) Q :=
  .gassign fun σ hQ => ⟨_, evalExpr_of_total h σ, hQ⟩

/-- A total assignment followed by `c`. -/
theorem assign_seq {x : Var} {e : Expr} {R : Assn} {c : Cmd} {Q : Exit → Prop}
    (h : exprTotal e = true) (hc : HoareP F Γ R c Q) :
    HoareP F Γ (fun σ => R (σ.updLocal x (exprVal e σ))) (.seq (.lassign x e) c) Q :=
  .seq (assign_total (Q := SeqPost R Q) h) hc

/-- `c` followed by a total assignment. -/
theorem seq_assign {x : Var} {e : Expr} {P : Assn} {c : Cmd} {Q : Exit → Prop}
    (hc : HoareP F Γ P c (SeqPost (fun σ => Q (.ok (σ.updLocal x (exprVal e σ)))) Q))
    (h : exprTotal e = true) : HoareP F Γ P (.seq c (.lassign x e)) Q :=
  .seq hc (assign_total h)

/-- A store, with the postcondition required of every state that agrees
    with the update (same locals and scalars, the array updated, the other
    arrays unchanged) instead of the updated state itself. -/
theorem store_cont {ga : GAVar} {idx val : Expr} {Q : Exit → Prop} :
    HoareP F Γ (fun σ => ∃ i v, evalExpr idx σ = .ok i ∧ evalExpr val σ = .ok v ∧
        0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length ∧
        ∀ τ : State, τ.loc = σ.loc → τ.glob.vars = σ.glob.vars →
          τ.glob.arrs ga = (σ.glob.arrs ga).set i.toNat v →
          (∀ gb, gb ≠ ga → τ.glob.arrs gb = σ.glob.arrs gb) → Q (.ok τ))
      (.store ga idx val) Q := by
  refine .store fun σ ⟨i, v, hi, hv, h0, hlt, hQ⟩ => ⟨i, v, hi, hv, h0, hlt, ?_⟩
  exact hQ _ rfl rfl (by hoare_simp) fun gb hb => by hoare_simp [hb]

/-! ## Backward rules

Each rule with the weakest precondition it allows: a derivation can be
written as a term following the program (`seq_bw` takes the second
command first, so its precondition is known when the first is derived),
starting from `strengthen`, and the only remaining premise is one
implication between assertions.  Loops need their invariant
(`while_bw I`). -/

section Backward

variable {Q : Exit → Prop}

theorem skip_bw : HoareP F Γ (fun σ => Q (.ok σ)) .skip Q :=
  .skip fun _ h => h

theorem lassign_bw {x : Var} {e : Expr} :
    HoareP F Γ (fun σ => ∃ v, evalExpr e σ = .ok v ∧ Q (.ok (σ.updLocal x v)))
      (.lassign x e) Q :=
  .lassign fun _ h => h

theorem gassign_bw {gx : GVar} {e : Expr} :
    HoareP F Γ (fun σ => ∃ v, evalExpr e σ = .ok v ∧ Q (.ok (σ.updGVar gx v)))
      (.gassign gx e) Q :=
  .gassign fun _ h => h

theorem store_bw {ga : GAVar} {idx val : Expr} :
    HoareP F Γ (fun σ => ∃ i v, evalExpr idx σ = .ok i ∧ evalExpr val σ = .ok v ∧
      0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length ∧
      Q (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v)))) (.store ga idx val) Q :=
  .store fun _ h => h

theorem havocL_bw {x : Var} :
    HoareP F Γ (fun σ => ∀ v, Q (.ok (σ.updLocal x v))) (.havocL x) Q :=
  .havocL fun _ h => h

theorem havocG_bw {gx : GVar} :
    HoareP F Γ (fun σ => ∀ v, Q (.ok (σ.updGVar gx v))) (.havocG gx) Q :=
  .havocG fun _ h => h

theorem assert_bw {b : BExpr} :
    HoareP F Γ (fun σ => evalBExpr b σ = .ok true ∧ Q (.ok σ)) (.assert b) Q :=
  .assert fun _ h => h

theorem assume_bw {b : BExpr} :
    HoareP F Γ (fun σ => ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → Q (.ok σ)))
      (.assume b) Q :=
  .assume fun _ h => h

theorem ret_bw : HoareP F Γ (fun σ => Q (.ret none σ)) .ret Q :=
  .ret fun _ h => h

theorem retv_bw {e : Expr} :
    HoareP F Γ (fun σ => ∃ v, evalExpr e σ = .ok v ∧ Q (.ret (some v) σ)) (.retv e) Q :=
  .retv fun _ h => h

theorem call_bw {p : PName} {args : List Expr} :
    HoareP F Γ (fun σ => ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      (Γ p).pre (σ.glob, vs) ∧
      ∀ e, (Γ p).post (σ.glob, vs) e → Q (.ok (afterCall σ e))) (.call p args) Q :=
  .call fun _ h => h

theorem lcall_bw {x : Var} {p : PName} {args : List Expr} :
    HoareP F Γ (fun σ => ∃ vs proc, evalArgs args σ = .ok vs ∧ F p = some proc ∧
      (Γ p).pre (σ.glob, vs) ∧
      ∀ e, (Γ p).post (σ.glob, vs) e →
        ∃ v, e.retVal = some v ∧ Q (.ok (afterLCall σ x v e))) (.lcall x p args) Q :=
  .lcall fun _ h => h

/-- A call, discarding the value, of a procedure specified with
    `Contract.returning`, as a backward rule. -/
theorem call_returning_bw {specs : List (PName × Contract)} {p : PName}
    {pre : InitialState → Prop} {post : InitialState → Int → GlobalState → Prop}
    {args : List Expr} (hs : specOf specs p = some (.returning pre post)) :
    HoareP F (specContracts F specs) (fun σ => ∃ vs proc, evalArgs args σ = .ok vs ∧
      F p = some proc ∧ vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ v γ', post (σ.glob, vs) v γ' → Q (.ok { glob := γ', loc := σ.loc })) (.call p args) Q :=
  call_returning hs fun _ h => h

/-- `x := p(…)` for a procedure specified with `Contract.returning`, as
    a backward rule. -/
theorem lcall_returning_bw {specs : List (PName × Contract)} {x : Var} {p : PName}
    {pre : InitialState → Prop} {post : InitialState → Int → GlobalState → Prop}
    {args : List Expr} (hs : specOf specs p = some (.returning pre post)) :
    HoareP F (specContracts F specs) (fun σ => ∃ vs proc, evalArgs args σ = .ok vs ∧
      F p = some proc ∧ vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ v γ', post (σ.glob, vs) v γ' → Q (.ok { glob := γ', loc := upd σ.loc x v }))
      (.lcall x p args) Q :=
  lcall_returning hs fun _ h => h

/-- A void call of a procedure specified with `Contract.void`, as a
    backward rule. -/
theorem call_void_bw {specs : List (PName × Contract)} {p : PName}
    {pre : InitialState → Prop} {post : InitialState → GlobalState → Prop}
    {args : List Expr} (hs : specOf specs p = some (.void pre post)) :
    HoareP F (specContracts F specs) (fun σ => ∃ vs proc, evalArgs args σ = .ok vs ∧
      F p = some proc ∧ vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ γ', post (σ.glob, vs) γ' → Q (.ok { glob := γ', loc := σ.loc })) (.call p args) Q :=
  call_void hs fun _ h => h

/-- `x := p(…)` through a framed `Contract.returning`, as a backward rule. -/
theorem lcall_returning_framed_bw {specs : List (PName × Contract)} {x : Var} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr}
    (hs : specOf specs p = some ((Contract.returning pre post).framed vars arrs)) :
    HoareP F (specContracts F specs) (fun σ => ∃ vs proc, evalArgs args σ = .ok vs ∧
      F p = some proc ∧ vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ v γ', post (σ.glob, vs) v γ' →
        (∀ g, g ∉ vars → γ'.vars g = σ.glob.vars g) →
        (∀ a, a ∉ arrs → γ'.arrs a = σ.glob.arrs a) →
        Q (.ok { glob := γ', loc := upd σ.loc x v })) (.lcall x p args) Q :=
  lcall_returning_framed hs fun _ h => h

/-- A call through a framed `Contract.returning`, as a backward rule. -/
theorem call_returning_framed_bw {specs : List (PName × Contract)} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr}
    (hs : specOf specs p = some ((Contract.returning pre post).framed vars arrs)) :
    HoareP F (specContracts F specs) (fun σ => ∃ vs proc, evalArgs args σ = .ok vs ∧
      F p = some proc ∧ vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ v γ', post (σ.glob, vs) v γ' →
        (∀ g, g ∉ vars → γ'.vars g = σ.glob.vars g) →
        (∀ a, a ∉ arrs → γ'.arrs a = σ.glob.arrs a) →
        Q (.ok { glob := γ', loc := σ.loc })) (.call p args) Q :=
  call_returning_framed hs fun _ h => h

/-- A void call through a framed `Contract.void`, as a backward rule. -/
theorem call_void_framed_bw {specs : List (PName × Contract)} {p : PName}
    {vars : List GVar} {arrs : List GAVar} {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {args : List Expr}
    (hs : specOf specs p = some ((Contract.void pre post).framed vars arrs)) :
    HoareP F (specContracts F specs) (fun σ => ∃ vs proc, evalArgs args σ = .ok vs ∧
      F p = some proc ∧ vs.length = proc.params.length ∧ pre (σ.glob, vs) ∧
      ∀ γ', post (σ.glob, vs) γ' →
        (∀ g, g ∉ vars → γ'.vars g = σ.glob.vars g) →
        (∀ a, a ∉ arrs → γ'.arrs a = σ.glob.arrs a) →
        Q (.ok { glob := γ', loc := σ.loc })) (.call p args) Q :=
  call_void_framed hs fun _ h => h

/-- Sequencing, second command first. -/
theorem seq_bw {P R : Assn} {c₁ c₂ : Cmd} (h₂ : HoareP F Γ R c₂ Q)
    (h₁ : HoareP F Γ P c₁ (SeqPost R Q)) : HoareP F Γ P (.seq c₁ c₂) Q :=
  .seq h₁ h₂

/-- A conditional: the guard evaluates, and each branch's precondition
    holds when the guard selects it. -/
theorem ite_bw {b : BExpr} {c₁ c₂ : Cmd} {P₁ P₂ : Assn}
    (h₁ : HoareP F Γ P₁ c₁ Q) (h₂ : HoareP F Γ P₂ c₂ Q) :
    HoareP F Γ (fun σ => ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → P₁ σ) ∧
      (bv = false → P₂ σ)) (.ite b c₁ c₂) Q := by
  refine .ite (fun σ ⟨bv, hb, _⟩ => ⟨bv, hb⟩) (strengthen h₁ ?_) (strengthen h₂ ?_)
  · rintro σ ⟨⟨bv, hb, h, -⟩, hb'⟩
    rw [hb'] at hb; cases hb; exact h rfl
  · rintro σ ⟨⟨bv, hb, -, h⟩, hb'⟩
    rw [hb'] at hb; cases hb; exact h rfl

/-- A loop from its invariant `I`: the body from its precondition `P`
    back into `I` (or a return satisfying `Q`), and in every state of the
    invariant the guard evaluates, selecting `P` or the exit. -/
theorem while_bw {b : BExpr} {c : Cmd} {P : Assn} (I : Assn)
    (hbody : HoareP F Γ P c (LoopPost I Q))
    (hvc : ∀ σ, I σ → ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → P σ) ∧
      (bv = false → Q (.ok σ))) :
    HoareP F Γ I (.whileDo b c) Q := by
  refine while_inv I (fun _ h => h) (fun σ hI => ?_) (strengthen hbody ?_)
  · obtain ⟨bv, hb, -, h⟩ := hvc σ hI
    exact ⟨bv, hb, h⟩
  · rintro σ ⟨hI, hb'⟩
    obtain ⟨bv, hb, h, -⟩ := hvc σ hI
    rw [hb'] at hb; cases hb; exact h rfl

/-- A loop heading a sequence, from its invariant `I` (`hoare_while I`):
    the rest `c₂` from its precondition `R`, the body back into `I` (or a
    return satisfying `Q`), and in every state of the invariant the guard
    evaluates, selecting the body's precondition `P` or `R`. -/
theorem while_seq_bw {b : BExpr} {c c₂ : Cmd} {P R : Assn} (I : Assn)
    (h₂ : HoareP F Γ R c₂ Q)
    (hbody : HoareP F Γ P c (LoopPost I Q))
    (hvc : ∀ σ, I σ → ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → P σ) ∧
      (bv = false → R σ)) :
    HoareP F Γ I (.seq (.whileDo b c) c₂) Q := by
  refine .seq (while_bw I (weaken hbody ?_) hvc) h₂
  rintro (σ | ⟨mv, σ⟩) h <;> exact h

/-- `while_framed` as a backward rule.  The precondition, of the
    loop-entry state `σe`: the invariant holds at entry, and in every
    state `σ` of the invariant agreeing with `σe` on what the loop does
    not write, the guard evaluates, selecting the body's precondition
    `P σe` or the exit. -/
theorem while_framed_bw {b : BExpr} {c : Cmd} (I : State → Assn) {P : State → Assn}
    (hbody : ∀ σe, HoareP F Γ (P σe) c (LoopPost (I σe) Q)) :
    HoareP F Γ (fun σe => I σe σe ∧ ∀ σ, I σe σ → Agree (.whileDo b c) σe σ →
      ∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → P σe σ) ∧ (bv = false → Q (.ok σ)))
      (.whileDo b c) Q := by
  refine while_framed I (fun σ h => h.1) (fun σe σ h hI hag => ?_)
    (fun σe h => strengthen (hbody σe) ?_)
  · obtain ⟨bv, hb, -, hq⟩ := h.2 σ hI hag
    exact ⟨bv, hb, hq⟩
  · rintro σ ⟨⟨hI, hag⟩, hb'⟩
    obtain ⟨bv, hb, hp, -⟩ := h.2 σ hI hag
    rw [hb'] at hb; cases hb; exact hp rfl

end Backward

/-! ## Task statements -/

/-- `ProgramProvable` from a valid table and `main`'s derivation. -/
theorem programProvable_of_valid {prog : Program} {s : Spec} {Γ : Contracts}
    (hΓ : Valid prog.table Γ)
    (hmain : ∃ proc, findProc prog.procs prog.main = some proc ∧
      ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
        HoareP prog.table Γ (fun σ => σ = σ₀) proc.body (s.post σ₀)) :
    ProgramProvable s prog :=
  ⟨Γ, hΓ, hmain⟩

/-- `ProgramProvable` from procedure contracts: each specified body, and
    `main`'s body, derived under the contracts of `specs`. -/
theorem programProvable_of_specs {prog : Program} {s : Spec} {specs : List (PName × Contract)}
    (hbodies : ∀ p ps, specOf specs p = some ps → ∃ proc, prog.table p = some proc ∧
      ∀ i : InitialState, i.2.length = proc.params.length → ps.pre i →
        HoareP prog.table (specContracts prog.table specs)
          (fun σ => σ = calleeEntry i.1 proc i.2) proc.body (ps.post i))
    (hmain : ∃ proc, findProc prog.procs prog.main = some proc ∧
      ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
        HoareP prog.table (specContracts prog.table specs)
          (fun σ => σ = σ₀) proc.body (s.post σ₀)) :
    ProgramProvable s prog :=
  ⟨_, specContracts_valid hbodies, hmain⟩

/-- `ProgramProvable` for a program whose `main` calls nothing: the table
    is empty (no procedure can be called). -/
theorem programProvable_of_main {prog : Program} {s : Spec}
    (hmain : ∃ proc, findProc prog.procs prog.main = some proc ∧
      ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
        HoareP prog.table (specContracts prog.table [])
          (fun σ => σ = σ₀) proc.body (s.post σ₀)) :
    ProgramProvable s prog :=
  programProvable_of_specs (specs := []) (fun _ _ h => nomatch h) hmain

/-! ## Tactics

* `hoare_bw`: on a goal `HoareP F Γ P c Q` whose precondition `P` is
  still to be determined (a metavariable), applies the backward rule of
  each command of `c`, sequences second command first.  A call under a
  table `specContracts F specs` goes through the callee's `Contract`
  when `specOf specs p` reduces to `Contract.returning`/`Contract.void`,
  framed or not (`call_returning_bw`, `lcall_returning_bw`,
  `call_void_bw`, and their `_framed_bw` forms, which add the frame as
  two hypotheses), and
  through the table itself otherwise (`call_bw`, `lcall_bw`).  Stops at
  loops (give the invariant with `apply while_bw I`, then `hoare_bw`
  again).  Leaves no goal for loop-free code.
* `hoare_vcg`: `apply strengthen` then `hoare_bw`: on any
  `HoareP` goal, leaves the derivation's loops and, last, the
  verification condition `∀ σ, P σ → wp σ`, which `hoare_simp`
  evaluates.
* `hoare_vcg [I₁, …, Iₙ]`: the same through loops, one invariant per
  loop in program order (an outer loop before the loops of its body):
  each loop goes through `while_bw Iₖ`.  Leaves one goal per loop, `∀ σ,
  Iₖ σ → ∃ bv, guard = .ok bv ∧ (bv = true → …) ∧ (bv = false → …)`,
  and, last, the verification condition.
* `hoare_while I`: on a goal whose command is a loop, or a sequence
  headed by a loop, applies `while_bw I` or `while_seq_bw I` (after
  `strengthen` when the precondition is not `I`) and derives the body and
  the rest backward (`hoare_bw`).
* `hoare_arith [h, …]`: `intros` (a verification condition `∀ σ, σ =
  σ₀ → …` becomes a statement of `σ₀`), `hoare_simp [h, …] at *`
  (every hypothesis and the goal in the rules' spelling `σ.loc`,
  `σ.glob.vars`, `σ.glob.arrs`), then `omega`, else `grind`: closes the
  goal or fails. -/

/-- Backward rules through a command: see the section header. -/
macro "hoare_bw" : tactic => `(tactic| repeat' (first
  | apply seq_bw
  | apply ite_bw
  | exact skip_bw
  | exact lassign_bw
  | exact gassign_bw
  | exact store_bw
  | exact havocL_bw
  | exact havocG_bw
  | exact assert_bw
  | exact assume_bw
  | exact ret_bw
  | exact retv_bw
  | exact call_returning_framed_bw (hs := rfl)
  | exact call_void_framed_bw (hs := rfl)
  | exact call_returning_bw (hs := rfl)
  | exact call_void_bw (hs := rfl)
  | exact call_bw
  | exact lcall_returning_framed_bw (hs := rfl)
  | exact lcall_returning_bw (hs := rfl)
  | exact lcall_bw))

/-- `strengthen` then `hoare_bw`: see the section header. -/
macro "hoare_vcg" : tactic => `(tactic| (apply strengthen; hoare_bw))

/-- One backward rule on the main goal, a sequence in program order
    (`HoareP.seq`: the first command first, the intermediate assertion
    found when the second is derived); `hoare_vcg [I₁, …]` uses it. -/
macro "hoare_bw_step" : tactic => `(tactic| first
  | apply HoareP.seq
  | apply ite_bw
  | exact skip_bw
  | exact lassign_bw
  | exact gassign_bw
  | exact store_bw
  | exact havocL_bw
  | exact havocG_bw
  | exact assert_bw
  | exact assume_bw
  | exact ret_bw
  | exact retv_bw
  | exact call_returning_framed_bw (hs := rfl)
  | exact call_void_framed_bw (hs := rfl)
  | exact call_returning_bw (hs := rfl)
  | exact call_void_bw (hs := rfl)
  | exact call_bw
  | exact lcall_returning_framed_bw (hs := rfl)
  | exact lcall_returning_bw (hs := rfl)
  | exact lcall_bw)

/-- `hoare_vcg` with one invariant per loop: see the section header. -/
syntax (name := hoareVcgInv) "hoare_vcg" " [" term,+ "]" : tactic

open Lean Elab Tactic in
/-- The traversal of `hoare_vcg [I₁, …]`: the backward rules depth
    first in program order, a loop through `while_bw` and the next
    invariant of `invs`.  Returns the goals left. -/
private partial def hoareVcgGo (invs : IO.Ref (List Term)) (g : MVarId) :
    TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  let step (tac : TacticM Unit) : TacticM (Option (List MVarId)) := do
    let s ← saveState
    try
      setGoals [g]
      tac
      return some (← getGoals)
    catch _ =>
      s.restore
      return none
  if let some gs ← step (evalTactic (← `(tactic| hoare_bw_step))) then
    return (← gs.mapM (hoareVcgGo invs)).flatten
  match ← invs.get with
  | I :: rest =>
    if let some gs ← step (evalTactic (← `(tactic| apply while_bw $I))) then
      invs.set rest
      return (← gs.mapM (hoareVcgGo invs)).flatten
    return [g]
  | [] => return [g]

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| hoare_vcg [$invs,*]) => do
    let ref ← IO.mkRef invs.getElems.toList
    evalTactic (← `(tactic| apply strengthen))
    match ← getGoals with
    | g :: rest =>
      let left ← hoareVcgGo ref g
      let unused := (← ref.get).length
      unless unused = 0 do
        throwError "hoare_vcg: {unused} invariant(s) unused (more invariants than loops, \
          or a loop the rules could not reach)"
      setGoals (← (left ++ rest).filterM fun g => return !(← g.isAssigned))
    | [] => pure ()

/-- A loop, or a sequence headed by a loop, from its invariant: see the
    section header. -/
macro "hoare_while " I:term : tactic => `(tactic| ((first
  | apply while_seq_bw $I
  | apply while_bw $I
  | (apply strengthen; first | apply while_seq_bw $I | apply while_bw $I)) <;> hoare_bw))

/-- Normalise every hypothesis and the goal, then `omega` or `grind`:
    see the section header. -/
syntax (name := hoareArith) "hoare_arith" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| hoare_arith $[[$xs,*]]?) =>
    `(tactic| ((try simp only [forall_eq, forall_eq']) <;> intros <;>
      (try hoare_simp $[[$xs,*]]? at *) <;> first | omega | grind))

end LHL.Hoare
