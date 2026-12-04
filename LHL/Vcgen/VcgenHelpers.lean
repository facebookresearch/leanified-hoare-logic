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
  Helpers for proving programs with the vcgen method: lemmas and tactics
  (untrusted; every lemma here is proved from the definitions of
  `LHL/Vcgen/Vcgen.lean`, none goes through the semantics or the
  metatheory).  This is the scope of a task:
  its import closure is `LHL.Core`, `LHL.Notation`, `LHL.Interp.Sound`
  (the interpreter), `LHL.Logic.Tables`, `LHL.Vcgen.Vcgen`
  and this file (and `Lean`, which the tactics are written in).

  The usual proof of `ProgramProvable spec program`:

      theorem main_vc : MainVC program [] spec [inv₁, inv₂] := by
        vc_gen [program, mainBody, spec, inv₁, inv₂]
        vc_intros
        vc_arith
        case while1.inductive => …        -- what is left, by hand
      theorem prog_ok : ProgramProvable spec program := .of_main main_vc

  (with procedures: `⟨annots, invs, cuts, procs_vc, main_vc⟩`; with
  `main` given a contract like any procedure: `.of_programVC h` from
  `h : ProgramVC program annots spec`.)

  * `vc_gen [defs]` unfolds the conditions (`MainVC`, `ProcsVC`,
    `ProgramVC`, `AdaptVC`, the generator) on the concrete program and
    annotations, evaluates expressions and frames, and simplifies.
  * `vc_split` splits the result into one goal per obligation, named
    after the program position it comes from (`while1.entry`,
    `while1.inductive`, `if2.cut.then`, `assign3.in_bounds`,
    `store1.bounds`, `assert1`, `call1.pre`, `ret1`, `post`; a goal after
    an uncut conditional `k`'s join is qualified `ifk_then` / `ifk_else`;
    a procedure's goals are prefixed by its name).  Hypotheses are named
    after their origin too: `invk` and `guardk` (loop `k`'s invariant and
    test), `condk` (the test of conditional `k`), `cutk` (its cut),
    `wframek_x` and `framek_x` (the frame of loop `k`, of cut `k`: `x`
    unchanged since the loop's, or the conditional's, entry; `…_glob`:
    all the globals), `callpostk` (call `k`'s postcondition), `assumek`;
    before the body, `hentry` (the entry state) and `hpre`, `hpre_1`, …
    (the precondition, then, in a procedure's body, the number of
    arguments); others `h`, `h_1`, …; the states `σwk` (an iteration
    of loop `k`), `σck` (after cut `k`), `σrk` (after call `k`); the
    other states are substituted or keep their binder's name (`σ'`).
    `k` is the rank of the command among those of its kind, in
    pre-order, from 1: `whilek` has the `k`-th invariant of the list,
    `ifk` the `k`-th cut.  The frame hypotheses are rewritten into the
    goal and the walk's other hypotheses, in chains (a slot after loop 2
    to its value at loop 2's entry, itself after loop 1 to its value at
    loop 1's entry, …), so that a slot no loop or cut wrote is stated
    about the entry state, and one set before a loop and not written in
    it by its value there.  The frame obligations are closed on the way,
    and so is an obligation that is literally a hypothesis (an invariant
    conjunct carried unchanged to a cut, say).  The walk only rewrites,
    splits and substitutes what it introduced itself (tracked by
    identity, see `WalkCtx`), and keeps the specification variables
    (`substitutable`).
  * `vc_intros`: `vc_split`, also taking apart the hypotheses: a
    conjunction `inv1 : A ∧ B` becomes `inv1_1 : A`, `inv1_2 : B`; an
    existential gives its witness and its body; the disjunction of an
    uncut conditional's join splits the goal in two (the author's own
    disjunctions stay whole).  A chain of `n` uncut conditionals followed
    by an obligation gives `2^n` goals; cuts keep it linear.
  * `vc_entry`: from the `IsEntryState` hypothesis (found by type), the
    entry state's facts `hloc : ∀ x, σ₀.loc x = 0` and `hlen_a` (the
    length of each declared array `a` whose size evaluates).
  * `vc_simp [extra] at h`: the method's simp set, `simp only
    [vc_simp_set, simprocs]`: the set registered in `Vcgen.lean` holds
    the lemmas of this file and generic state, `Int`, `Nat`, `List` and
    logic lemmas, tagged below (this file declares no `@[simp]`: Lean's
    default simp set is unchanged).  `vc_gen` ends with it.
  * `vc_arith`: on each goal, conjunct by conjunct, `assumption`, `rfl`,
    `omega`, then `grind` (given the shared read-after-store lemmas, and
    the lemmas in brackets: `vc_arith [LHL.Lib.sum_take_succ]`) within
    `vc.grindHeartbeats` thousand heartbeats per conjunct (the same budget
    for every conjunct; what `grind` closes within it can still change with
    the text before the goal and with the elaboration mode, which the
    checker and comparator both fix to `Elab.async false`); what is left
    stays, unchanged.

  Ported from Leanified's `vc_*` tactics: the origin names of goals and
  hypotheses, the frames, the splitting of nested joins and of
  hypotheses, the `&&`/`||` guard normalisation, the per-conjunct `grind`,
  the list lemmas.
-/

import Lean
import LHL.Vcgen.Vcgen
import LHL.Notation
import LHL.Interp.Sound

namespace LHL.Vcgen

open LHL

/-! ## Markers -/

section
variable {s : String} {k : Nat} {b : Bool} {P : Prop}

theorem lbl_true : Lbl s True ↔ True := Iff.rfl
theorem at_true : At s k True ↔ True := Iff.rfl
theorem rest_true : Rest True ↔ True := Iff.rfl
theorem hyp_true : Hyp s k True ↔ True := Iff.rfl
theorem hyp_false : Hyp s k False ↔ False := Iff.rfl
theorem join_true : Join k b True ↔ True := Iff.rfl
theorem join_false : Join k b False ↔ False := Iff.rfl
theorem inProc_true : InProc s True ↔ True := Iff.rfl
/-- An empty region. -/
theorem at_rest : At s k (Rest P) ↔ P := Iff.rfl

end

/-! ## Evaluation -/

section
variable {α : Type} {σ : State} {k : Int → Prop}

theorem okThen_ok {v : α} {k : α → Prop} : OkThen (.ok v) k ↔ k v := Iff.rfl
theorem okThen_error {f : Fault} {k : α → Prop} : OkThen (.error f : Except Fault α) k ↔ False :=
  Iff.rfl

theorem okThen_ite {c : Prop} [Decidable c] {r₁ r₂ : Except Fault α} {k : α → Prop} :
    OkThen (if c then r₁ else r₂) k ↔ (c → OkThen r₁ k) ∧ (¬ c → OkThen r₂ k) := by
  by_cases h : c <;> simp [h]

theorem okThen_lit {n : Int} : OkThen (evalExpr (.lit n) σ) k ↔ k n := Iff.rfl
theorem okThen_lvar {x : Var} : OkThen (evalExpr (.lvar x) σ) k ↔ k (σ.loc x) := Iff.rfl
theorem okThen_gvar {gx : GVar} : OkThen (evalExpr (.gvar gx) σ) k ↔ k (σ.glob.vars gx) :=
  Iff.rfl

theorem okThen_aread {ga : GAVar} {idx : Expr} :
    OkThen (evalExpr (.aread ga idx) σ) k ↔
      OkThen (evalExpr idx σ) fun i =>
        Lbl "in_bounds" (0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length) ∧
        k ((σ.glob.arrs ga)[i.toNat]?.getD 0) := by
  simp only [evalExpr]
  cases evalExpr idx σ with
  | error f => exact Iff.rfl
  | ok i =>
      simp only [okThen_ok, Lbl]
      by_cases h0 : 0 ≤ i
      · simp only [h0, ite_true, true_and]
        by_cases hl : i.toNat < (σ.glob.arrs ga).length
        · simp [hl, okThen_ok]
        · simp [hl, okThen_error]
      · simp [h0, okThen_error]

theorem okThen_intBinop {op : IntBinOp} {e₁ e₂ : Expr} :
    OkThen (evalExpr (.intBinop op e₁ e₂) σ) k ↔
      OkThen (evalExpr e₁ σ) fun a => OkThen (evalExpr e₂ σ) fun b => OkThen (op.apply a b) k := by
  simp only [evalExpr]
  cases evalExpr e₁ σ <;> try exact Iff.rfl
  cases evalExpr e₂ σ <;> exact Iff.rfl

theorem okThen_add {a b : Int} : OkThen (IntBinOp.add.apply a b) k ↔ k (a + b) := Iff.rfl
theorem okThen_sub {a b : Int} : OkThen (IntBinOp.sub.apply a b) k ↔ k (a - b) := Iff.rfl
theorem okThen_mul {a b : Int} : OkThen (IntBinOp.mul.apply a b) k ↔ k (a * b) := Iff.rfl
theorem okThen_div {a b : Int} :
    OkThen (IntBinOp.div.apply a b) k ↔ Lbl "div_nonzero" (b ≠ 0) ∧ k (a / b) := by
  by_cases h : b = 0 <;> simp [IntBinOp.apply, h, okThen_ok, okThen_error, Lbl]
theorem okThen_mod {a b : Int} :
    OkThen (IntBinOp.mod.apply a b) k ↔ Lbl "div_nonzero" (b ≠ 0) ∧ k (a % b) := by
  by_cases h : b = 0 <;> simp [IntBinOp.apply, h, okThen_ok, okThen_error, Lbl]

theorem okThen_intUnop {op : IntUnOp} {e : Expr} :
    OkThen (evalExpr (.intUnop op e) σ) k ↔ OkThen (evalExpr e σ) fun v => k (op.apply v) := by
  simp only [evalExpr]
  cases evalExpr e σ <;> exact Iff.rfl

/-! Bit-vector values are stated as `Int` formulas (`LHL/Lib/Data.lean`):
`a % 2 ^ w` for the unsigned reading of `a`, `a.bmod (2 ^ w)` for the
signed one. -/

theorem okThen_bvLit {w : Nat} {n : Int} :
    OkThen (evalExpr (.bvLit w n) σ) k ↔ k (n % 2 ^ w) := by
  rw [LHL.Lib.evalExpr_bvLit]; exact Iff.rfl

theorem okThen_bvCast {w : Nat} {e : Expr} :
    OkThen (evalExpr (.bvCast w e) σ) k ↔ OkThen (evalExpr e σ) fun v => k (v % 2 ^ w) := by
  rw [LHL.Lib.evalExpr_bvCast]
  cases evalExpr e σ <;> exact Iff.rfl

theorem okThen_bvSCast {w : Nat} {e : Expr} :
    OkThen (evalExpr (.bvSCast w e) σ) k ↔ OkThen (evalExpr e σ) fun v => k (v.bmod (2 ^ w)) := by
  rw [LHL.Lib.evalExpr_bvSCast]
  cases evalExpr e σ <;> exact Iff.rfl

theorem okThen_bvUnop {w : Nat} {op : BvUnOp} {e : Expr} :
    OkThen (evalExpr (.bvUnop w op e) σ) k ↔ OkThen (evalExpr e σ) fun v => k (op.apply w v) := by
  simp only [evalExpr]
  cases evalExpr e σ <;> exact Iff.rfl

theorem okThen_bvBinop {w : Nat} {op : BvBinOp} {e₁ e₂ : Expr} :
    OkThen (evalExpr (.bvBinop w op e₁ e₂) σ) k ↔
      OkThen (evalExpr e₁ σ) fun a => OkThen (evalExpr e₂ σ) fun b =>
        OkThen (op.apply w a b) k := by
  simp only [evalExpr]
  cases evalExpr e₁ σ <;> try exact Iff.rfl
  cases evalExpr e₂ σ <;> exact Iff.rfl

section bv
variable {w : Nat} {a b : Int}

theorem okThen_bv_add : OkThen (BvBinOp.add.apply w a b) k ↔ k ((a + b) % 2 ^ w) := by
  rw [LHL.Lib.bvBinop_add]; exact Iff.rfl
theorem okThen_bv_sub : OkThen (BvBinOp.sub.apply w a b) k ↔ k ((a - b) % 2 ^ w) := by
  rw [LHL.Lib.bvBinop_sub]; exact Iff.rfl
theorem okThen_bv_mul : OkThen (BvBinOp.mul.apply w a b) k ↔ k ((a * b) % 2 ^ w) := by
  rw [LHL.Lib.bvBinop_mul]; exact Iff.rfl
theorem okThen_bv_and : OkThen (BvBinOp.and.apply w a b) k ↔
    k (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  rw [LHL.Lib.bvBinop_and]; exact Iff.rfl
theorem okThen_bv_or : OkThen (BvBinOp.or.apply w a b) k ↔
    k (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  rw [LHL.Lib.bvBinop_or]; exact Iff.rfl
theorem okThen_bv_xor : OkThen (BvBinOp.xor.apply w a b) k ↔
    k (((a % 2 ^ w).toNat ^^^ (b % 2 ^ w).toNat : Nat) : Int) := by
  rw [LHL.Lib.bvBinop_xor]; exact Iff.rfl
theorem okThen_bv_shl : OkThen (BvBinOp.shl.apply w a b) k ↔
    k (a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w) := by
  rw [LHL.Lib.bvBinop_shl]; exact Iff.rfl
theorem okThen_bv_lshr : OkThen (BvBinOp.lshr.apply w a b) k ↔
    k (a % 2 ^ w / 2 ^ (b % 2 ^ w).toNat) := by
  rw [LHL.Lib.bvBinop_lshr]; exact Iff.rfl
theorem okThen_bv_ashr : OkThen (BvBinOp.ashr.apply w a b) k ↔
    k (a.bmod (2 ^ w) / 2 ^ (b % 2 ^ w).toNat % 2 ^ w) := by
  rw [LHL.Lib.bvBinop_ashr]; exact Iff.rfl
theorem okThen_bv_udiv : OkThen (BvBinOp.udiv.apply w a b) k ↔
    Lbl "div_nonzero" (b % 2 ^ w ≠ 0) ∧ k (a % 2 ^ w / (b % 2 ^ w)) := by
  rw [LHL.Lib.bvBinop_udiv]
  by_cases h : b % 2 ^ w = 0 <;> simp [h, okThen_ok, okThen_error, Lbl]
theorem okThen_bv_urem : OkThen (BvBinOp.urem.apply w a b) k ↔
    Lbl "div_nonzero" (b % 2 ^ w ≠ 0) ∧ k (a % 2 ^ w % (b % 2 ^ w)) := by
  rw [LHL.Lib.bvBinop_urem]
  by_cases h : b % 2 ^ w = 0 <;> simp [h, okThen_ok, okThen_error, Lbl]
theorem okThen_bv_sdiv : OkThen (BvBinOp.sdiv.apply w a b) k ↔
    Lbl "div_nonzero" (b % 2 ^ w ≠ 0) ∧ k ((a.bmod (2 ^ w)).tdiv (b.bmod (2 ^ w)) % 2 ^ w) := by
  rw [LHL.Lib.bvBinop_sdiv]
  by_cases h : b % 2 ^ w = 0 <;> simp [h, okThen_ok, okThen_error, Lbl]
theorem okThen_bv_srem : OkThen (BvBinOp.srem.apply w a b) k ↔
    Lbl "div_nonzero" (b % 2 ^ w ≠ 0) ∧ k ((a.bmod (2 ^ w)).tmod (b.bmod (2 ^ w)) % 2 ^ w) := by
  rw [LHL.Lib.bvBinop_srem]
  by_cases h : b % 2 ^ w = 0 <;> simp [h, okThen_ok, okThen_error, Lbl]

end bv

variable {kb : Bool → Prop}

theorem okThen_tt : OkThen (evalBExpr .tt σ) kb ↔ kb true := Iff.rfl
theorem okThen_ff : OkThen (evalBExpr .ff σ) kb ↔ kb false := Iff.rfl

theorem okThen_intCmp {op : IntCmpOp} {e₁ e₂ : Expr} :
    OkThen (evalBExpr (.intCmp op e₁ e₂) σ) kb ↔
      OkThen (evalExpr e₁ σ) fun a => OkThen (evalExpr e₂ σ) fun b => kb (op.apply a b) := by
  simp only [evalBExpr]
  cases evalExpr e₁ σ <;> try exact Iff.rfl
  cases evalExpr e₂ σ <;> exact Iff.rfl

theorem okThen_bvCmp {w : Nat} {op : BvCmpOp} {e₁ e₂ : Expr} :
    OkThen (evalBExpr (.bvCmp w op e₁ e₂) σ) kb ↔
      OkThen (evalExpr e₁ σ) fun a => OkThen (evalExpr e₂ σ) fun b => kb (op.apply w a b) := by
  simp only [evalBExpr]
  cases evalExpr e₁ σ <;> try exact Iff.rfl
  cases evalExpr e₂ σ <;> exact Iff.rfl

theorem okThen_not {b : BExpr} :
    OkThen (evalBExpr (.not b) σ) kb ↔ OkThen (evalBExpr b σ) fun v => kb (!v) := by
  simp only [evalBExpr]
  cases evalBExpr b σ <;> exact Iff.rfl

/-! ### Short-circuit tests

`b₁ && b₂` and `b₁ || b₂` evaluate `b₂` only when `b₁` does not decide
the test.  `vc_gen` states the rest of the body once, of the boolean
`v₁ && v₂` (`v₁ || v₂`) of both values, which it turns into `∧` (`∨`),
and asks separately that `b₂` evaluates without fault when it is
evaluated (an array read in bounds, a nonzero divisor): the rest is never
copied into the two cases of `b₁`. -/

/-! The value an expression has when it evaluates (`exprVal_of_ok`):
the same `Int` formulas as the `okThen_*` lemmas, total (an array read
is `l[i.toNat]?.getD 0`, a division Lean's `/`), so that the second
operand of a short circuit is stated once whatever the first gives. -/

/-- `IntBinOp.apply` without its faults. -/
def intBinopVal : IntBinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b

/-- `BvBinOp.apply` without its faults, as `Int` formulas. -/
def bvBinopVal (w : Nat) : BvBinOp → Int → Int → Int
  | .add, a, b => (a + b) % 2 ^ w
  | .sub, a, b => (a - b) % 2 ^ w
  | .mul, a, b => (a * b) % 2 ^ w
  | .udiv, a, b => a % 2 ^ w / (b % 2 ^ w)
  | .urem, a, b => a % 2 ^ w % (b % 2 ^ w)
  | .sdiv, a, b => (a.bmod (2 ^ w)).tdiv (b.bmod (2 ^ w)) % 2 ^ w
  | .srem, a, b => (a.bmod (2 ^ w)).tmod (b.bmod (2 ^ w)) % 2 ^ w
  | .and, a, b => (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int)
  | .or, a, b => (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int)
  | .xor, a, b => (((a % 2 ^ w).toNat ^^^ (b % 2 ^ w).toNat : Nat) : Int)
  | .shl, a, b => a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w
  | .lshr, a, b => a % 2 ^ w / 2 ^ (b % 2 ^ w).toNat
  | .ashr, a, b => a.bmod (2 ^ w) / 2 ^ (b % 2 ^ w).toNat % 2 ^ w

/-- The value of `e` in `σ` when it evaluates. -/
def exprVal : Expr → State → Int
  | .lit n, _ => n
  | .lvar x, σ => σ.loc x
  | .gvar gx, σ => σ.glob.vars gx
  | .aread ga idx, σ => (σ.glob.arrs ga)[(exprVal idx σ).toNat]?.getD 0
  | .intBinop op e₁ e₂, σ => intBinopVal op (exprVal e₁ σ) (exprVal e₂ σ)
  | .intUnop op e, σ => op.apply (exprVal e σ)
  | .bvLit w n, _ => n % 2 ^ w
  | .bvCast w e, σ => exprVal e σ % 2 ^ w
  | .bvSCast w e, σ => (exprVal e σ).bmod (2 ^ w)
  | .bvUnop w op e, σ => op.apply w (exprVal e σ)
  | .bvBinop w op e₁ e₂, σ => bvBinopVal w op (exprVal e₁ σ) (exprVal e₂ σ)

/-- The value of `b` in `σ` when it evaluates. -/
def bexprVal : BExpr → State → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .intCmp op e₁ e₂, σ => op.apply (exprVal e₁ σ) (exprVal e₂ σ)
  | .bvCmp w op e₁ e₂, σ => op.apply w (exprVal e₁ σ) (exprVal e₂ σ)
  | .not b, σ => !bexprVal b σ
  | .and b₁ b₂, σ => bexprVal b₁ σ && bexprVal b₂ σ
  | .or b₁ b₂, σ => bexprVal b₁ σ || bexprVal b₂ σ

theorem intBinopVal_of_ok {op : IntBinOp} {a b v : Int} (h : op.apply a b = .ok v) :
    intBinopVal op a b = v := by
  cases op <;> simp only [IntBinOp.apply] at h <;> (try split at h) <;>
    first | cases h; rfl | simp at h

theorem bvBinopVal_of_ok {w : Nat} {op : BvBinOp} {a b v : Int} (h : op.apply w a b = .ok v) :
    bvBinopVal w op a b = v := by
  cases op <;>
    simp only [LHL.Lib.bvBinop_add, LHL.Lib.bvBinop_sub, LHL.Lib.bvBinop_mul,
      LHL.Lib.bvBinop_udiv, LHL.Lib.bvBinop_urem, LHL.Lib.bvBinop_sdiv, LHL.Lib.bvBinop_srem,
      LHL.Lib.bvBinop_and, LHL.Lib.bvBinop_or, LHL.Lib.bvBinop_xor, LHL.Lib.bvBinop_shl,
      LHL.Lib.bvBinop_lshr, LHL.Lib.bvBinop_ashr] at h <;> (try split at h) <;>
    first | cases h; rfl | simp at h

theorem exprVal_of_ok : ∀ (e : Expr) {σ : State} {v : Int}, evalExpr e σ = .ok v →
    exprVal e σ = v
  | .lit _, _, _, h | .lvar _, _, _, h | .gvar _, _, _, h => by cases h; rfl
  | .aread ga idx, σ, v, h => by
      simp only [evalExpr] at h
      cases hi : evalExpr idx σ with
      | error f => simp [hi] at h
      | ok i =>
          simp only [hi] at h
          have hv := exprVal_of_ok idx hi
          split at h
          · split at h
            · rename_i v' hv'
              cases h
              simp [exprVal, hv, hv']
            · cases h
          · cases h
  | .intBinop op e₁ e₂, σ, v, h => by
      simp only [evalExpr] at h
      cases h₁ : evalExpr e₁ σ with
      | error f => simp [h₁] at h
      | ok a =>
          cases h₂ : evalExpr e₂ σ with
          | error f => simp [h₁, h₂] at h
          | ok b =>
              simp only [h₁, h₂] at h
              simp only [exprVal, exprVal_of_ok e₁ h₁, exprVal_of_ok e₂ h₂, intBinopVal_of_ok h]
  | .intUnop op e, σ, v, h => by
      simp only [evalExpr] at h
      cases h₁ : evalExpr e σ with
      | error f => simp [h₁] at h
      | ok a => simp only [h₁, Except.ok.injEq] at h; simp [exprVal, exprVal_of_ok e h₁, h]
  | .bvLit w n, σ, v, h => by
      rw [LHL.Lib.evalExpr_bvLit] at h; cases h; rfl
  | .bvCast w e, σ, v, h => by
      rw [LHL.Lib.evalExpr_bvCast] at h
      cases h₁ : evalExpr e σ with
      | error f => simp [h₁, Except.bind] at h
      | ok a =>
          simp only [h₁, Except.bind, Except.ok.injEq] at h
          simp [exprVal, exprVal_of_ok e h₁, h]
  | .bvSCast w e, σ, v, h => by
      rw [LHL.Lib.evalExpr_bvSCast] at h
      cases h₁ : evalExpr e σ with
      | error f => simp [h₁, Except.bind] at h
      | ok a =>
          simp only [h₁, Except.bind, Except.ok.injEq] at h
          simp [exprVal, exprVal_of_ok e h₁, h]
  | .bvUnop w op e, σ, v, h => by
      simp only [evalExpr] at h
      cases h₁ : evalExpr e σ with
      | error f => simp [h₁] at h
      | ok a => simp only [h₁, Except.ok.injEq] at h; simp [exprVal, exprVal_of_ok e h₁, h]
  | .bvBinop w op e₁ e₂, σ, v, h => by
      simp only [evalExpr] at h
      cases h₁ : evalExpr e₁ σ with
      | error f => simp [h₁] at h
      | ok a =>
          cases h₂ : evalExpr e₂ σ with
          | error f => simp [h₁, h₂] at h
          | ok b =>
              simp only [h₁, h₂] at h
              simp only [exprVal, exprVal_of_ok e₁ h₁, exprVal_of_ok e₂ h₂, bvBinopVal_of_ok h]

theorem bexprVal_of_ok : ∀ (b : BExpr) {σ : State} {v : Bool}, evalBExpr b σ = .ok v →
    bexprVal b σ = v
  | .tt, _, _, h | .ff, _, _, h => by cases h; rfl
  | .intCmp op e₁ e₂, σ, v, h | .bvCmp _ op e₁ e₂, σ, v, h => by
      simp only [evalBExpr] at h
      cases h₁ : evalExpr e₁ σ with
      | error f => simp [h₁] at h
      | ok a =>
          cases h₂ : evalExpr e₂ σ with
          | error f => simp [h₁, h₂] at h
          | ok b =>
              simp only [h₁, h₂, Except.ok.injEq] at h
              simp [bexprVal, exprVal_of_ok e₁ h₁, exprVal_of_ok e₂ h₂, h]
  | .not b, σ, v, h => by
      simp only [evalBExpr] at h
      cases h₁ : evalBExpr b σ with
      | error f => simp [h₁] at h
      | ok a => simp only [h₁, Except.ok.injEq] at h; simp [bexprVal, bexprVal_of_ok b h₁, h]
  | .and b₁ b₂, σ, v, h | .or b₁ b₂, σ, v, h => by
      simp only [evalBExpr] at h
      cases h₁ : evalBExpr b₁ σ with
      | error f => simp [h₁] at h
      | ok a =>
          cases h₂ : evalBExpr b₂ σ with
          | error f => cases a <;> simp_all [bexprVal_of_ok b₁ h₁, bexprVal]
          | ok c =>
              cases a <;> simp_all [bexprVal_of_ok b₁ h₁, bexprVal_of_ok b₂ h₂, bexprVal]

/-- `k` of the value of `e` (continuation form, as `OkThen`: `vc_gen`
    computes it with the `eVal_*` lemmas, the values bound before any
    comparison is formed). -/
def EVal (e : Expr) (σ : State) (k : Int → Prop) : Prop := k (exprVal e σ)

/-- `k` of the value of `b`. -/
def BVal (b : BExpr) (σ : State) (kb : Bool → Prop) : Prop := kb (bexprVal b σ)

section
variable {k : Int → Prop}
theorem eVal_lit {n : Int} : EVal (.lit n) σ k ↔ k n := Iff.rfl
theorem eVal_lvar {x : Var} : EVal (.lvar x) σ k ↔ k (σ.loc x) := Iff.rfl
theorem eVal_gvar {gx : GVar} : EVal (.gvar gx) σ k ↔ k (σ.glob.vars gx) := Iff.rfl
theorem eVal_aread {ga : GAVar} {idx : Expr} :
    EVal (.aread ga idx) σ k ↔ EVal idx σ fun i => k ((σ.glob.arrs ga)[i.toNat]?.getD 0) :=
  Iff.rfl
theorem eVal_intBinop {op : IntBinOp} {e₁ e₂ : Expr} :
    EVal (.intBinop op e₁ e₂) σ k ↔ EVal e₁ σ fun a => EVal e₂ σ fun b => k (intBinopVal op a b) :=
  Iff.rfl
theorem eVal_intUnop {op : IntUnOp} {e : Expr} :
    EVal (.intUnop op e) σ k ↔ EVal e σ fun v => k (op.apply v) := Iff.rfl
theorem eVal_bvLit {w : Nat} {n : Int} : EVal (.bvLit w n) σ k ↔ k (n % 2 ^ w) := Iff.rfl
theorem eVal_bvCast {w : Nat} {e : Expr} :
    EVal (.bvCast w e) σ k ↔ EVal e σ fun v => k (v % 2 ^ w) := Iff.rfl
theorem eVal_bvSCast {w : Nat} {e : Expr} :
    EVal (.bvSCast w e) σ k ↔ EVal e σ fun v => k (v.bmod (2 ^ w)) := Iff.rfl
theorem eVal_bvUnop {w : Nat} {op : BvUnOp} {e : Expr} :
    EVal (.bvUnop w op e) σ k ↔ EVal e σ fun v => k (op.apply w v) := Iff.rfl
theorem eVal_bvBinop {w : Nat} {op : BvBinOp} {e₁ e₂ : Expr} :
    EVal (.bvBinop w op e₁ e₂) σ k ↔
      EVal e₁ σ fun a => EVal e₂ σ fun b => k (bvBinopVal w op a b) := Iff.rfl
end

theorem bVal_tt : BVal .tt σ kb ↔ kb true := Iff.rfl
theorem bVal_ff : BVal .ff σ kb ↔ kb false := Iff.rfl
theorem bVal_intCmp {op : IntCmpOp} {e₁ e₂ : Expr} :
    BVal (.intCmp op e₁ e₂) σ kb ↔ EVal e₁ σ fun a => EVal e₂ σ fun b => kb (op.apply a b) :=
  Iff.rfl
theorem bVal_bvCmp {w : Nat} {op : BvCmpOp} {e₁ e₂ : Expr} :
    BVal (.bvCmp w op e₁ e₂) σ kb ↔ EVal e₁ σ fun a => EVal e₂ σ fun b => kb (op.apply w a b) :=
  Iff.rfl
theorem bVal_not {b : BExpr} : BVal (.not b) σ kb ↔ BVal b σ fun v => kb (!v) := Iff.rfl
theorem bVal_and {b₁ b₂ : BExpr} :
    BVal (.and b₁ b₂) σ kb ↔ BVal b₁ σ fun v₁ => BVal b₂ σ fun v₂ => kb (v₁ && v₂) := Iff.rfl
theorem bVal_or {b₁ b₂ : BExpr} :
    BVal (.or b₁ b₂) σ kb ↔ BVal b₁ σ fun v₁ => BVal b₂ σ fun v₂ => kb (v₁ || v₂) := Iff.rfl

/-- The expression evaluates without fault in every state (no array
    read, no division or remainder). -/
def exprNoFault : Expr → Bool
  | .lit _ | .lvar _ | .gvar _ | .bvLit .. => true
  | .aread .. => false
  | .intBinop op e₁ e₂ =>
      (match op with | .div | .mod => false | _ => true) && exprNoFault e₁ && exprNoFault e₂
  | .intUnop _ e | .bvCast _ e | .bvSCast _ e | .bvUnop _ _ e => exprNoFault e
  | .bvBinop _ op e₁ e₂ =>
      (match op with | .udiv | .urem | .sdiv | .srem => false | _ => true) &&
        exprNoFault e₁ && exprNoFault e₂

def bexprNoFault : BExpr → Bool
  | .tt | .ff => true
  | .intCmp _ e₁ e₂ | .bvCmp _ _ e₁ e₂ => exprNoFault e₁ && exprNoFault e₂
  | .not b => bexprNoFault b
  | .and b₁ b₂ | .or b₁ b₂ => bexprNoFault b₁ && bexprNoFault b₂

/-- `a && b` where `b` is only meaningful when `a` holds (it may fault
    otherwise): its falsity is stated `a = false ∨ (a = true ∧ b = false)`. -/
def scAnd (a b : Bool) : Bool := a && b

/-- `a || b` where `b` is only meaningful when `a` fails: its truth is
    stated `a = true ∨ (a = false ∧ b = true)`. -/
def scOr (a b : Bool) : Bool := a || b

section
variable {a b : Bool}
theorem scAnd_eq_true : scAnd a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide
theorem scAnd_eq_false : scAnd a b = false ↔ a = false ∨ (a = true ∧ b = false) := by
  cases a <;> cases b <;> decide
theorem scOr_eq_true : scOr a b = true ↔ a = true ∨ (a = false ∧ b = true) := by
  cases a <;> cases b <;> decide
theorem scOr_eq_false : scOr a b = false ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide
end

/-- `&&`: the rest `kb` is stated once, of the value of both operands,
    and the second operand's evaluation without fault, when the first is
    true, is a separate obligation.  When the second operand can fault,
    the test's falsity keeps the first operand's truth in its second case
    (`scAnd`). -/
theorem okThen_and {b₁ b₂ : BExpr} :
    OkThen (evalBExpr (.and b₁ b₂) σ) kb ↔
      OkThen (evalBExpr b₁ σ) fun v =>
        (v = true → OkThen (evalBExpr b₂ σ) fun _ => True) ∧
        BVal b₂ σ fun v₂ => kb (if bexprNoFault b₂ then v && v₂ else scAnd v v₂) := by
  have hs : ∀ v v₂, (if bexprNoFault b₂ then v && v₂ else scAnd v v₂) = (v && v₂) := by
    intro v v₂; split <;> rfl
  simp only [hs, evalBExpr]
  cases evalBExpr b₁ σ with
  | error f => exact Iff.rfl
  | ok v =>
      cases v
      · simp [okThen_ok, BVal]
      · cases h₂ : evalBExpr b₂ σ with
        | error f => simp [okThen_ok, okThen_error, BVal]
        | ok c => simp [okThen_ok, BVal, bexprVal_of_ok b₂ h₂]

/-- `||`: as `okThen_and`, the second operand evaluated when the first
    is false (`scOr` when it can fault). -/
theorem okThen_or {b₁ b₂ : BExpr} :
    OkThen (evalBExpr (.or b₁ b₂) σ) kb ↔
      OkThen (evalBExpr b₁ σ) fun v =>
        (v = false → OkThen (evalBExpr b₂ σ) fun _ => True) ∧
        BVal b₂ σ fun v₂ => kb (if bexprNoFault b₂ then v || v₂ else scOr v v₂) := by
  have hs : ∀ v v₂, (if bexprNoFault b₂ then v || v₂ else scOr v v₂) = (v || v₂) := by
    intro v v₂; split <;> rfl
  simp only [hs, evalBExpr]
  cases evalBExpr b₁ σ with
  | error f => exact Iff.rfl
  | ok v =>
      cases v
      · cases h₂ : evalBExpr b₂ σ with
        | error f => simp [okThen_ok, okThen_error, BVal]
        | ok c => simp [okThen_ok, BVal, bexprVal_of_ok b₂ h₂]
      · simp [okThen_ok, BVal]

theorem okThen_args_nil {k : List Int → Prop} : OkThen (evalArgs [] σ) k ↔ k [] := Iff.rfl

theorem okThen_args_cons {e : Expr} {es : List Expr} {k : List Int → Prop} :
    OkThen (evalArgs (e :: es) σ) k ↔
      OkThen (evalExpr e σ) fun v => OkThen (evalArgs es σ) fun vs => k (v :: vs) := by
  simp only [evalArgs]
  cases evalExpr e σ <;> try exact Iff.rfl
  cases evalArgs es σ <;> exact Iff.rfl

end

theorem forall_exit {P : Exit → Prop} :
    (∀ e, P e) ↔ (∀ σ, P (.ok σ)) ∧ ∀ mv σ, P (.ret mv σ) :=
  ⟨fun h => ⟨fun _ => h _, fun _ _ => h _⟩, fun h e => by cases e <;> simp_all⟩

theorem retThen_ok {σ : State} {k : Int → Prop} : retThen (.ok σ) k ↔ False := Iff.rfl
theorem retThen_none {σ : State} {k : Int → Prop} : retThen (.ret none σ) k ↔ False := Iff.rfl
theorem retThen_some {v : Int} {σ : State} {k : Int → Prop} :
    retThen (.ret (some v) σ) k ↔ k v := Iff.rfl

/-! ## Arrays, entry states, parameters

An array read is `l[i]?.getD 0` (`okThen_aread`, with `i` in bounds); a
store is `l.set i v`.  The lemmas about them are the shared ones of
`LHL/Lib/Data.lean` (`LHL.Lib.getD_set`, `getD_set_toNat`, `length_set`,
`sum_take_succ`, …), which `vc_arith` gives to `grind`; the entry-state
lemmas are those of `LHL/Lib/Eval.lean` (`LHL.Lib.entry_loc`,
`entry_length`, `entry_lengths`). -/

/-- `entry_loc`, pointwise (the form `vc_entry` adds). -/
theorem entry_loc_apply {prog : Program} {σ₀ : State} (h : IsEntryState prog σ₀) (x : Var) :
    σ₀.loc x = 0 := by
  rw [LHL.Lib.entry_loc h]

/-- An entry state is the callee entry of `main` called with no argument
    from its own globals. -/
theorem calleeEntry_nil_of_entry {prog : Program} {σ₀ : State} (h : IsEntryState prog σ₀)
    (proc : Proc) : calleeEntry σ₀.glob proc [] = σ₀ := by
  have hl := LHL.Lib.entry_loc h
  have hp := LHL.Lib.assignParams_nil_right proc.params
  cases σ₀
  simp only at hl
  simp only [calleeEntry, hp, hl]

/-- With `LHL.Lib.assignParams_cons'`, a parameter reads its argument in
    the array-read form: the first one `args[0]?.getD 0`, … -/
theorem headD_eq_getD (l : List Int) : l.headD 0 = l[0]?.getD 0 := by
  cases l <;> rfl

theorem getD_tail (l : List Int) (i : Nat) : l.tail[i]?.getD 0 = l[i + 1]?.getD 0 := by
  cases l <;> simp

/-! ## Monotonicity of the generator

`vcj` is monotone in its two continuations (the condition after falling
off the end, `K`, and after a return, `R`): the consequence rule of the
method. -/

theorem OkThen.mono {α : Type} {r : Except Fault α} {k k' : α → Prop}
    (h : ∀ v, k v → k' v) : OkThen r k → OkThen r k' := by
  cases r with
  | error _ => exact id
  | ok v => exact h v

theorem retThen.mono {e : Exit} {k k' : Int → Prop} (h : ∀ v, k v → k' v) :
    retThen e k → retThen e k' := by
  cases e with
  | ok _ => exact id
  | ret mv _ =>
      cases mv with
      | none => exact id
      | some v => exact h v

/-- **Consequence**: weakening the continuations weakens the conditions. -/
theorem vcj_mono {F : ProcTable} {Γ : Contracts} {U V : List Slot} {σ₀ : State} (c : ACmd) :
    ∀ {R R' : Exit → Prop} {k : Ix} {K K' : State → Prop} {σ : State},
      (∀ σ, K σ → K' σ) → (∀ e, R e → R' e) →
      vcj F Γ U V σ₀ R k c K σ → vcj F Γ U V σ₀ R' k c K' σ := by
  induction c with
  | skip => intro _ _ _ _ _ _ hK _ h; exact hK _ h
  | lassign | gassign =>
      intro _ _ _ _ _ _ hK _ h
      simp only [vcj, At, Rest] at h ⊢
      exact OkThen.mono (fun _ => hK _) h
  | store =>
      intro _ _ _ _ _ _ hK _ h
      simp only [vcj, At, Rest, Lbl] at h ⊢
      exact OkThen.mono (fun _ => OkThen.mono fun _ h => ⟨h.1, hK _ h.2⟩) h
  | havocL | havocG =>
      intro _ _ _ _ _ _ hK _ h
      simp only [vcj] at h ⊢
      exact fun v => hK _ (h v)
  | assert =>
      intro _ _ _ _ _ _ hK _ h
      simp only [vcj, At, Rest] at h ⊢
      exact OkThen.mono (fun _ h => ⟨h.1, hK _ h.2⟩) h
  | assume =>
      intro _ _ _ _ _ _ hK _ h
      simp only [vcj, At, Rest, Hyp] at h ⊢
      exact OkThen.mono (fun _ h ha => hK _ (h ha)) h
  | ret => intro _ _ _ _ _ _ _ hR h; exact hR _ h
  | retv =>
      intro _ _ _ _ _ _ _ hR h
      simp only [vcj, At] at h ⊢
      exact OkThen.mono (fun _ => hR _) h
  | call =>
      intro _ _ _ _ _ _ hK _ h
      simp only [vcj, At, Rest, callVC, Lbl, Hyp] at h ⊢
      exact OkThen.mono (fun _ h => ⟨h.1, h.2.1, fun e he => hK _ (h.2.2 e he)⟩) h
  | lcall =>
      intro _ _ _ _ _ _ hK _ h
      simp only [vcj, At, Rest, callVC, Lbl, Hyp] at h ⊢
      exact OkThen.mono
        (fun _ h => ⟨h.1, h.2.1, fun e he => retThen.mono (fun _ => hK _) (h.2.2 e he)⟩) h
  | seq c₁ c₂ ih₁ ih₂ =>
      intro _ _ _ _ _ _ hK hR h
      simp only [vcj] at h ⊢
      exact ih₁ (fun _ => ih₂ hK hR) hR h
  | ite b c₁ c₂ cut ih₁ ih₂ =>
      intro _ _ _ _ _ _ hK hR h
      cases cut with
      | none =>
          simp only [vcj, At, Rest, Hyp] at h ⊢
          exact ⟨OkThen.mono (fun _ h => ⟨fun hc => ih₁ (fun _ => id) hR (h.1 hc),
              fun hc => ih₂ (fun _ => id) hR (h.2 hc)⟩) h.1,
            fun σ' hr => hK _ (h.2 σ' hr)⟩
      | some φ =>
          simp only [vcj, At, Rest, Hyp] at h ⊢
          exact ⟨OkThen.mono (fun _ h => ⟨fun hc => ih₁ (fun _ => id) hR (h.1 hc),
              fun hc => ih₂ (fun _ => id) hR (h.2 hc)⟩) h.1,
            fun σ' hφ hf => hK _ (h.2 σ' hφ hf)⟩
  | whileDo inv b c ih =>
      intro _ _ _ _ _ _ hK hR h
      simp only [vcj, At, Rest, Hyp, Lbl] at h ⊢
      exact ⟨h.1, fun σ' hi hf => OkThen.mono
        (fun _ h => ⟨fun hg => ih (fun _ => id) hR (h.1 hg), fun hg => hK _ (h.2 hg)⟩)
        (h.2 σ' hi hf)⟩

/-! ## Whole programs -/

/-- With no annotation there is nothing to check (and no procedure can
    be called). -/
theorem procsVC_nil (prog : Program) : ProcsVC prog [] := fun _ h => nomatch h

/-- A program whose `main` meets its specification with no procedure
    annotated. -/
theorem ProgramProvable.of_main {S : Spec} {P : Program} {invs : List Inv}
    {cuts : List (Option Inv)} (h : MainVC P [] S invs cuts) : ProgramProvable S P :=
  ⟨[], invs, cuts, procsVC_nil P, h⟩

/-- `main` verified like any procedure, through its annotation `a`
    (contract, invariants, cuts): if `main`'s contract (`a.contract`,
    with the arity check under `a.arity`), called with no argument from
    an entry state that `s` admits, has its precondition and its
    postcondition gives `s`, then `main`'s body meets `s` with `a`'s
    invariants and cuts. -/
theorem MainVC.of_procVC {P : Program} {A : Annots} {s : Spec} {a : ProcAnn}
    (hmain : (P.table P.main).isSome = true)
    (hvc : ProcVC P.table (globalSlots P) A P.main a)
    (hadapt : ∀ σ₀, IsEntryState P σ₀ → s.pre σ₀ →
      (a.contract P.table P.main).pre (σ₀.glob, []) ∧
        ∀ e, a.spec.post (σ₀.glob, []) e → s.post σ₀ e) :
    MainVC P A s a.invs a.cuts := by
  obtain ⟨proc, hproc⟩ := Option.isSome_iff_exists.mp hmain
  refine ⟨proc, hproc, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨hp, hq⟩ := hadapt σ₀ hentry hpre
  obtain ⟨harity, hp⟩ := ProcAnn.contract_pre.1 hp
  have h := hvc proc hproc (σ₀.glob, []) hp fun hb => harity hb proc hproc
  simp only [InProc, calleeEntry_nil_of_entry hentry proc] at h
  exact vcj_mono _ (fun σ h => hq _ h) hq h

/-- **Through `main`'s contract**: the conditions `ProgramVC` (every
    annotated procedure, `main` included, meets its contract, and
    `main`'s contract gives the specification on entry states) are a
    proof in the method. -/
theorem ProgramProvable.of_programVC {S : Spec} {P : Program} {A : Annots}
    (h : ProgramVC P A S) : ProgramProvable S P := by
  obtain ⟨hprocs, hmain, hadapt⟩ := h
  cases ha : findAnn A P.main with
  | none =>
      -- `main` is not annotated: its contract is `unusable`, so no entry
      -- state meets `S.pre` and any annotation of `main` will do
      refine ⟨A, [], [], hprocs, ?_⟩
      obtain ⟨proc, hproc⟩ := Option.isSome_iff_exists.mp hmain
      refine ⟨proc, hproc, fun σ₀ hentry hpre => ?_⟩
      have := (hadapt σ₀ hentry hpre).1
      simp only [annContracts, ha, Contract.unusable] at this
  | some a =>
      refine ⟨A, a.invs, a.cuts, hprocs, MainVC.of_procVC hmain
        (hprocs _ (findAnn_mem ha) ha) fun σ₀ hentry hpre => ?_⟩
      have := hadapt σ₀ hentry hpre
      simp only [annContracts, ha] at this
      exact ⟨this.1, by simpa only [ProcAnn.contract_post] using this.2⟩

/-! ## Call frames

A callee's contract `Contract.framed vars arrs c` (`LHL/Logic/Tables.lean`)
also says that every global scalar outside `vars` and every array
outside `arrs` ends as the call found it.  `vc_gen` states that part of
the postcondition under the marker `CallFrame`; `vc_split` turns it
into frame hypotheses `cframek_1` (the scalars) and `cframek_2` (the
arrays) of call `k`, which it rewrites with like the loop and cut
frames: what the callee does not write is stated about the state
before the call.  In the callee's own conditions the marker is a goal,
proved like any other. -/

/-- The frame part of a framed contract's postcondition. -/
def CallFrame (P : Prop) : Prop := P

theorem framed_post_callFrame {vars : List GVar} {arrs : List GAVar} {c : Contract}
    {i : InitialState} {e : Exit} :
    (Contract.framed vars arrs c).post i e ↔
      c.post i e ∧ CallFrame ((∀ g, g ∉ vars → e.state.glob.vars g = i.1.vars g) ∧
        (∀ a, a ∉ arrs → e.state.glob.arrs a = i.1.arrs a)) := Iff.rfl

theorem callFrame_true : CallFrame True ↔ True := Iff.rfl

/-! ## `vc_simp`: the method's simp set

A dedicated set, `vc_simp_set` (registered in `LHL/Vcgen/Vcgen.lean`,
filled here): the state updates and the evaluation leftovers of the
generator, the markers, and generic arithmetic, logic and list facts;
the simprocs are listed in `vc_simp` itself.  Lean's default simp set
is never used by the `vc_*` tactics, and this file declares no `@[simp]`
lemma. -/

attribute [vc_simp_set]
  IntCmpOp.apply IntUnOp.apply State.updLocal State.updGVar State.updArr upd calleeEntry
  assignParams State.lv State.gv State.arr GlobalState.gv GlobalState.arr lbl_true at_true
  rest_true hyp_true hyp_false join_true join_false inProc_true at_rest callFrame_true
  Var.mk.injEq GVar.mk.injEq GAVar.mk.injEq GlobalState.mk.injEq
  true_and and_true and_self and_self_left and_false false_and and_imp not_and implies_true
  false_implies forall_const imp_self forall_exists_index forall_eq exists_eq_left'
  exists_false or_false or_self ne_eq gt_iff_lt ge_iff_le not_false_eq_true
  not_true_eq_false Decidable.not_not Std.le_refl Int.lt_irrefl Int.not_lt Int.not_le
  Int.sub_nonneg Int.sub_pos Int.neg_nonneg Int.neg_neg_iff_pos Int.natCast_nonneg
  Int.zero_le_ofNat Int.add_le_add_iff_right Int.add_lt_add_iff_right
  Int.sub_le_sub_right_iff Int.zero_add Int.add_zero Int.mul_zero Int.zero_mul Int.one_mul
  Int.mul_one Int.sub_self Int.sub_zero Int.sub_add_cancel Int.add_sub_cancel Int.zero_ediv
  Int.dvd_mul_right Int.natCast_add Int.ofNat_eq_natCast Int.cast_ofNat_Int Int.toNat_zero
  Int.toNat_one Int.pred_toNat Int.lt_toNat Nat.sub_self Nat.zero_le Nat.lt_one_iff
  Nat.not_lt_zero Nat.sub_eq_zero_of_le
  List.getD_eq_getElem?_getD List.append_nil List.cons.injEq List.not_mem_nil List.mem_cons
  List.headD_cons List.tail_cons Option.getD_some headD_eq_getD getD_tail
  Int.emod_emod

-- the shared library (`LHL/Lib/Data.lean`, `LHL/Lib/Eval.lean`): arrays,
-- parameters, and the value of every bit-vector operator and comparison
attribute [vc_simp_set]
  LHL.Lib.length_set LHL.Lib.set_set_same LHL.Lib.getD_nil LHL.Lib.getD_cons_zero
  LHL.Lib.getD_cons_succ LHL.Lib.assignParams_cons' LHL.Lib.assignParams_nil
  LHL.Lib.val_ofVal LHL.Lib.toInt_ofVal LHL.Lib.ofVal_eq_zero_iff
  LHL.Lib.bvUnop_neg LHL.Lib.bvUnop_not LHL.Lib.bvCmp_eq LHL.Lib.bvCmp_ne LHL.Lib.bvCmp_ult
  LHL.Lib.bvCmp_ule LHL.Lib.bvCmp_ugt LHL.Lib.bvCmp_uge LHL.Lib.bvCmp_slt LHL.Lib.bvCmp_sle
  LHL.Lib.bvCmp_sgt LHL.Lib.bvCmp_sge

/-- `simp only` with the method's simp set (`vc_simp_set`, plus the
    lemmas in brackets), at the goal or at the given locations. -/
syntax "vc_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? :
  tactic

macro_rules
  | `(tactic| vc_simp $[[$xs,*]]? $[$loc]?) => do
      let xs := xs.map (·.getElems) |>.getD #[]
      `(tactic| simp only [vc_simp_set,
          String.reduceEq, ↓reduceIte, Nat.reduceAdd, Int.reduceEq, Int.reduceNeg, Int.reduceLE,
          Int.reduceLT, Int.reduceToNat, Int.reducePow, Int.reduceDiv, Int.reduceMul,
          Int.reduceMod, $xs,*] $[$loc]?)

/-! ## `vc_gen` -/

/-- Unfold the whole-program conditions and the generator on a concrete
    program and annotation, then simplify with `vc_simp`.  Extra simp lemmas go in
    brackets: `vc_gen [mySpec, myInv]`. -/
syntax "vc_gen" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| vc_gen $[[$xs,*]]?) => do
      let xs := xs.map (·.getElems) |>.getD #[]
      `(tactic| (
        simp only [ProgramVC, ProcsVC, MainVC, ProcVC, AdaptVC, findAnn, annContracts,
          ProcAnn.contract, Contract.withArity, List.length_cons, List.length_nil, true_implies,
          Program.table, tableOf, findProc, annot, annotAux, List.headD, Prod.forall,
          List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil,
          List.tail, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
          implies_true, and_true, Option.map_some, Option.map_none, Option.isSome_some,
          reduceCtorEq, PName.mk.injEq, String.reduceEq, ite_true, ite_false, forall_eq',
          Option.some.injEq, forall_apply_eq_imp_iff, forall_eq, exists_eq_left, exists_eq_left',
          vcj, rel, callPost, callVC, retThen_ok, retThen_none, retThen_some,
          forall_exit, Option.forall, Exit.state, Exit.retVal,
          Ix.zero, Ix.add, ACmd.ix, Nat.add_zero, Nat.zero_add,
          frameAfter, entryFrame, globalSlots, Frame, Slot.Same, hasGlob, Slot.isGlob,
          Slot.isGlobal, ACmd.writes, List.filter_cons, List.filter_nil, Slot.loc.injEq,
          Slot.gvar.injEq, Slot.arr.injEq, Var.mk.injEq, GVar.mk.injEq, GAVar.mk.injEq,
          decide_true, decide_false, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
          Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, eq_self_iff_true, Bool.true_eq_false,
          lbl_true, at_true, rest_true, hyp_true, hyp_false, join_true, join_false, inProc_true,
          at_rest, PName.name,
          okThen_ok, okThen_error, okThen_ite, okThen_lit, okThen_lvar, okThen_gvar,
          okThen_aread, okThen_intBinop, okThen_add, okThen_sub, okThen_mul, okThen_div,
          okThen_mod, okThen_intUnop, okThen_bvLit, okThen_bvCast, okThen_bvSCast,
          okThen_bvUnop, okThen_bvBinop, okThen_tt, okThen_ff, okThen_intCmp, okThen_bvCmp,
          okThen_not, okThen_and, okThen_or, exprNoFault, bexprNoFault, scAnd_eq_true,
          scAnd_eq_false, scOr_eq_true, scOr_eq_false, bVal_tt, bVal_ff, bVal_intCmp, bVal_bvCmp, bVal_not,
          bVal_and, bVal_or, eVal_lit, eVal_lvar, eVal_gvar, eVal_aread, eVal_intBinop,
          eVal_intUnop, eVal_bvLit, eVal_bvCast, eVal_bvSCast, eVal_bvUnop, eVal_bvBinop,
          intBinopVal, bvBinopVal,
          okThen_args_nil, okThen_args_cons,
          okThen_bv_add, okThen_bv_sub, okThen_bv_mul, okThen_bv_and, okThen_bv_or,
          okThen_bv_xor, okThen_bv_shl, okThen_bv_lshr, okThen_bv_ashr, okThen_bv_udiv,
          okThen_bv_urem, okThen_bv_sdiv, okThen_bv_srem, LHL.Lib.bvUnop_neg,
          LHL.Lib.bvUnop_not, LHL.Lib.bvCmp_eq, LHL.Lib.bvCmp_ne, LHL.Lib.bvCmp_ult,
          LHL.Lib.bvCmp_ule, LHL.Lib.bvCmp_ugt, LHL.Lib.bvCmp_uge, LHL.Lib.bvCmp_slt,
          LHL.Lib.bvCmp_sle, LHL.Lib.bvCmp_sgt, LHL.Lib.bvCmp_sge, framed_post_callFrame,
          Contract.framed_pre,
          Expr.ofNat_def, Expr.neg_def, Expr.add_def, Expr.sub_def, Expr.mul_def,
          Expr.div_def, Expr.mod_def, IntCmpOp.apply, IntUnOp.apply, decide_eq_true_eq,
          decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.and_eq_true, Bool.or_eq_true,
          Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_true', Bool.not_eq_false',
          $xs,*]
        all_goals vc_simp [$xs,*]))

/-! ## `vc_split`, `vc_intros` -/

section Walk
open Lean Meta Elab Tactic

/-- Where the walk is: the procedure, the regions entered (innermost
    first, each with the label path it interrupted), the label path in
    the innermost region, the join qualifiers; whether the body's
    conditions have started (a marker was crossed: the hypotheses
    introduced before are the entry state's and the precondition's); the
    hypotheses and variables the walk introduced, the frame hypotheses
    among them, and the variables it keeps (`substitutable`).  They are
    tracked by identity (through every substitution and case split), so
    that a hypothesis of the user's is never rewritten, substituted away
    or taken for a frame. -/
structure WalkCtx where
  proc : Name := .anonymous
  regions : List (Name × Name) := []
  leaf : Name := .anonymous
  quals : List Name := []
  body : Bool := false
  own : List FVarId := []
  frames : List FVarId := []
  keep : List FVarId := []

/-- The tag of a goal at `c`. -/
def WalkCtx.tag (c : WalkCtx) : Name :=
  let r := match c.regions with
    | (n, _) :: _ => n
    | [] => .anonymous
  let t := c.quals.foldl (fun acc q => acc ++ q) (c.proc ++ r ++ c.leaf)
  if t.isAnonymous then `vc else t

/-- Track the hypotheses through a substitution (dropping those it
    removed). -/
def WalkCtx.mapSubst (c : WalkCtx) (s : FVarSubst) : WalkCtx :=
  let m (l : List FVarId) : List FVarId := l.filterMap fun h => match s.get h with
    | Lean.Expr.fvar h' => some h'
    | _ => none
  { c with own := m c.own, frames := m c.frames, keep := m c.keep }

/-- Track the hypotheses through renamings `(old, new)`. -/
def WalkCtx.rename (c : WalkCtx) (ren : List (FVarId × FVarId)) : WalkCtx :=
  let m (l : List FVarId) : List FVarId := l.map fun h => (ren.lookup h).getD h
  { c with own := m c.own, frames := m c.frames }

def WalkCtx.addOwn (c : WalkCtx) (hs : List FVarId) : WalkCtx := { c with own := hs ++ c.own }

/-- A string literal. -/
def strLit? (e : Lean.Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

/-- A natural number literal (or a closed `Nat` term that evaluates). -/
def natLit? (e : Lean.Expr) : MetaM (Option Nat) := do
  if let some n ← evalNat e then return some n
  let e' ← whnfD e
  evalNat e'

/-- `kind` followed by `k`. -/
def kindName (kind : String) (k : Nat) : Name := Name.mkSimple s!"{kind}{k}"

/-- A frame base name, `framek…` (a cut's) or `wframek…` (a loop's): the
    names the walk derives from the generator's `Hyp "frame"` and
    `Hyp "wframe"` markers (never a user's name). -/
def isFrameName (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "frame" || s.startsWith "wframe" || s.startsWith "cframe"

/-- The call frame name of call `k`'s postcondition `callpostk…`. -/
def cframeName (base : Name) : Name :=
  let s := base.toString
  let k := ((s.drop "callpost".length).takeWhile Char.isDigit).toString
  Name.mkSimple s!"cframe{k}"

/-- The marker `n` with `arity` arguments at the head of `e`. -/
def isMarker (e : Lean.Expr) (n : Name) (arity : Nat) : Bool := e.isAppOfArity n arity

/-- The name of the hypothesis `d` (a `Hyp` or `Join` marker), if any. -/
def hypName? (d : Lean.Expr) : MetaM (Option Name) := do
  let d := d.cleanupAnnotations
  if isMarker d ``Hyp 3 then
    let some kind := strLit? (d.getArg! 0) | return none
    let some k ← natLit? (d.getArg! 1) | return none
    return some (kindName kind k)
  if isMarker d ``Join 3 then
    let some k ← natLit? (d.getArg! 0) | return none
    return some (kindName "cond" k)
  return none

/-- The name a state introduced before hypothesis `d` gets. -/
def stateName? (d : Lean.Expr) : MetaM (Option Name) := do
  let d := d.cleanupAnnotations
  if isMarker d ``Hyp 3 then
    let some kind := strLit? (d.getArg! 0) | return none
    let some k ← natLit? (d.getArg! 1) | return none
    match kind with
    | "inv" => return some (Name.mkSimple s!"σw{k}")
    | "cut" => return some (Name.mkSimple s!"σc{k}")
    | "callpost" => return some (Name.mkSimple s!"σr{k}")
    | _ => return none
  return none

/-- The name of a state `x` that a conjunction `e` describes: after the
    first `Hyp` marker about `x` that names states (`σwk`, `σck`, `σrk`). -/
partial def witnessStateName? (x e : Lean.Expr) : MetaM (Option Name) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``And 2 then
    if let some n ← witnessStateName? x e.appFn!.appArg! then return some n
    return ← witnessStateName? x e.appArg!
  if e.isAppOfArity ``Exists 2 then
    let p := e.appArg!
    if p.isLambda then
      return ← withLocalDeclD `y p.bindingDomain! fun y =>
        witnessStateName? x (p.bindingBody!.instantiate1 y)
    return none
  if isMarker e ``Hyp 3 && (e.getArg! 2).containsFVar x.fvarId! then
    return ← stateName? e
  return none

/-- The slot an equation of a frame is about: `x` for `σ.loc "x"`,
    `n` for `σ.glob.vars "n"`, `a` for `σ.glob.arrs "a"`, `glob` for
    `σ.glob`. -/
def frameSlot? (t : Lean.Expr) : Option String := do
  let some (_, l, _) := t.cleanupAnnotations.eq? | none
  let l := l.consumeMData
  let lit (e : Lean.Expr) : Option String := strLit? e.consumeMData.appArg!
  if l.isAppOfArity ``State.loc 2 then lit (l.getArg! 1)
  else if l.isAppOfArity ``GlobalState.vars 2 then lit (l.getArg! 1)
  else if l.isAppOfArity ``GlobalState.arrs 2 then lit (l.getArg! 1)
  else if l.isAppOfArity ``State.glob 1 then some "glob"
  else none

/-- The conjuncts of `e` (nested `∧`, through `Lbl`), with their proofs
    from `p`. -/
partial def conjuncts (e p : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let e' := e.cleanupAnnotations
  if isMarker e' ``Lbl 2 then return ← conjuncts e'.appArg! p
  if e'.isAppOfArity ``And 2 then
    let a := e'.appFn!.appArg!
    let b := e'.appArg!
    return (← conjuncts a (mkApp3 (mkConst ``And.left) a b p)) ++
      (← conjuncts b (mkApp3 (mkConst ``And.right) a b p))
  return #[(e, p)]

/-- A scalar type (`Int`, `Nat`, `Bool`): the type of a specification
    variable. -/
def isScalar (t : Lean.Expr) : MetaM Bool := do
  let t ← whnfR (← instantiateMVars t)
  return t.isConstOf ``Int || t.isConstOf ``Nat || t.isConstOf ``Bool

/-- Does the hypothesis base name `n` come from the user's own formulas
    (the precondition, an invariant, a cut)? -/
def isSpecBase (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "hpre" || s.startsWith "inv" || s.startsWith "cut"

/-- A variable the walk may substitute away: one it introduced itself,
    and not one it keeps.  Never substituted: the variables of the
    user's context, and the specification variables, i.e. the scalar
    variables the precondition binds (`∀ n, …` before the body) and the
    scalar witnesses of an existential in the precondition, an
    invariant or a cut.  Substituted: the generator's own states, exits,
    argument lists, and the witnesses of a callee's contract and its
    return value (they abbreviate the call's arguments and result). -/
def substitutable (c : WalkCtx) (x : FVarId) : Bool := c.own.contains x && !c.keep.contains x

/-- Substitute an equation `x = t` (eliminating `x`) or `t = x`, `x` a
    `substitutable` local; the variable eliminated, the substitution and
    the goal, or `none`. -/
def substVar? (g : MVarId) (h : FVarId) (c : WalkCtx) :
    MetaM (Option (FVarId × FVarSubst × MVarId)) := g.withContext do
  let d ← instantiateMVars (← h.getType)
  let some (_, l, r) := d.cleanupAnnotations.eq? | return none
  if let .fvar x := l.consumeMData then
    if substitutable c x then
      if let some r ← observing? (substCore g h (symm := false)) then return some (x, r)
  if let .fvar x := r.consumeMData then
    if substitutable c x then
      if let some r ← observing? (substCore g h (symm := true)) then return some (x, r)
  return none

/-- Map pending hypotheses through a substitution (dropping those it
    removed). -/
def mapPending (s : FVarSubst) (hs : List (FVarId × Name)) : List (FVarId × Name) :=
  hs.filterMap fun (h, n) => match s.get h with
    | Lean.Expr.fvar h' => some (h', n)
    | _ => none

/-- Is `e` (an `∨`) the join of an uncut conditional: is its first
    disjunct a `Join` or starts with one? -/
def isJoinOr (e : Lean.Expr) : Bool :=
  let e := e.cleanupAnnotations
  e.isAppOfArity ``Or 2 &&
    let a := e.appFn!.appArg!.cleanupAnnotations
    isMarker a ``Join 3 ||
      (a.isAppOfArity ``And 2 && isMarker a.appFn!.appArg!.cleanupAnnotations ``Join 3)

/-- The base names whose conjuncts keep the base, numbered by
    `getUnusedName` (`hpre`, `hpre_1`, …), rather than `base_1`, `base_2`. -/
def isPlainBase (n : Name) : Bool := n == `h || n == `hpre || n == `hentry

mutual
/-- Take apart the pending hypotheses `hs` of `g`, in order, each with
    the base of its name.  `deep`: split conjunctions, existentials and
    joins. -/
partial def walkHyps (g : MVarId) (hs : List (FVarId × Name)) (c : WalkCtx) (deep : Bool) :
    MetaM (List (MVarId × WalkCtx)) := do
  match hs with
  | [] => return [(g, c)]
  | (h, base) :: rest => g.withContext do
    unless (← getLCtx).contains h do return ← walkHyps g rest c deep
    let d ← instantiateMVars (← h.getType)
    let d := d.cleanupAnnotations
    if isMarker d ``Hyp 3 then
      let g' ← g.replaceLocalDeclDefEq h d.appArg!
      match ← hypName? d with
      | some n =>
        let n' := ((← getLCtx).erase h).getUnusedName n
        let g' ← g'.rename h n'
        return ← walkHyps g' ((h, n) :: rest) c deep
      | none => return ← walkHyps g' ((h, base) :: rest) c deep
    if isMarker d ``Lbl 2 || isMarker d ``InProc 2 then
      let g' ← g.replaceLocalDeclDefEq h d.appArg!
      return ← walkHyps g' ((h, base) :: rest) c deep
    if isMarker d ``CallFrame 1 then
      -- a framed callee's frame: frame hypotheses `cframek_1`, `cframek_2`
      let g' ← g.replaceLocalDeclDefEq h d.appArg!
      let n := cframeName base
      let g' ← g'.rename h (((← getLCtx).erase h).getUnusedName n)
      return ← walkHyps g' ((h, n) :: rest) c deep
    if !deep && d.isAppOfArity ``And 2 && isMarker d.appArg!.cleanupAnnotations ``CallFrame 1 then
      -- a framed callee's postcondition: the contract's part, and the frame
      let a := d.appFn!.appArg!
      let b := d.appArg!
      let un := (← h.getDecl).userName
      let (fvs, g') ← g.assertHypotheses #[
        { userName := un, type := a, value := mkApp3 (mkConst ``And.left) a b (mkFVar h) },
        { userName := cframeName base, type := b,
          value := mkApp3 (mkConst ``And.right) a b (mkFVar h) }]
      let g' ← g'.tryClear h
      let new := fvs.toList.map fun f => (f, base)
      return ← walkHyps g' (new ++ rest) (c.addOwn fvs.toList) deep
    if isMarker d ``Join 3 then
      let some k ← natLit? (d.getArg! 0) | return ← walkHyps g rest c deep
      let br := (d.getArg! 1).isConstOf ``Bool.true
      let q := Name.mkSimple s!"if{k}_{if br then "then" else "else"}"
      let g' ← g.replaceLocalDeclDefEq h d.appArg!
      let n := (← getLCtx).getUnusedName (kindName "cond" k)
      let g' ← g'.rename h n
      return ← walkHyps g' ((h, n) :: rest) { c with quals := c.quals ++ [q] } deep
    let isFrame := isFrameName base
    let c := if isFrame && !c.frames.contains h then { c with frames := h :: c.frames } else c
    if isFrame && !(base.toString.contains '_') then
      if let some x := frameSlot? d then
        let n := ((← getLCtx).erase h).getUnusedName (Name.mkSimple s!"{base}_{x}")
        let g' ← g.rename h n
        return ← walkHyps g' rest c deep
    -- a frame equation is never substituted away (its value side may be a
    -- variable: a value set before the loop): it is a rewrite rule
    if isFrame && d.isAppOfArity ``Eq 3 then
      return ← walkHyps g rest c deep
    if d.isAppOfArity ``Eq 3 then
      if let some (x, s, g') ← substVar? g h c then
        return ← walkHyps g' (mapPending s rest) ({ c with own := c.own.erase x }.mapSubst s) deep
      return ← walkHyps g rest c deep
    if d.isAppOfArity ``And 2 && (deep || isFrame) then
      let parts ← conjuncts d (mkFVar h)
      let lctx ← getLCtx
      let mut taken : List Name := []
      let mut hyps : Array Hypothesis := #[]
      let mut i := 0
      for (ty, pf) in parts do
        i := i + 1
        let raw : Name :=
          if isFrame then
            match frameSlot? ty with
            | some x => Name.mkSimple s!"{base}_{x}"
            | none => base.appendIndexAfter i
          else if isPlainBase base then base else base.appendIndexAfter i
        let lctx' := lctx.erase h
        let mut nm := raw
        let mut j := 1
        while taken.contains nm || (lctx'.findFromUserName? nm).isSome do
          nm := raw.appendIndexAfter j
          j := j + 1
        taken := nm :: taken
        hyps := hyps.push { userName := nm, type := ty, value := pf }
      let (fvs, g') ← g.assertHypotheses hyps
      let g' ← g'.tryClear h
      let new := (fvs.toList.zip (hyps.toList.map (·.userName)))
      return ← walkHyps g' (new ++ rest) (c.addOwn fvs.toList) deep
    if deep && d.isAppOfArity ``Exists 2 then
      let p := d.appArg!
      let mut w := if p.isLambda then p.bindingName!.eraseMacroScopes else `w
      if p.isLambda && p.bindingDomain!.isConstOf ``State then
        if let some sn ← withLocalDeclD `x p.bindingDomain! fun x =>
            witnessStateName? x (p.bindingBody!.instantiate1 x) then
          w := sn
      let subs ← g.cases h
      let some sg := subs[0]? | return []
      let rest' := mapPending sg.subst rest
      let mut c' := c.mapSubst sg.subst
      let mut g' := sg.mvarId
      let mut new : List (FVarId × Name) := []
      if let some (Lean.Expr.fvar wv) := sg.fields[0]? then
        let n := (← g'.getDecl).lctx.getUnusedName w
        g' ← g'.rename wv n
        c' := c'.addOwn [wv]
        if isSpecBase base && (← isScalar (← g'.withContext wv.getType)) then
          c' := { c' with keep := wv :: c'.keep }
      if let some (Lean.Expr.fvar hv) := sg.fields[1]? then
        let n := (← g'.getDecl).lctx.getUnusedName base
        g' ← g'.rename hv n
        new := [(hv, base)]
        c' := c'.addOwn [hv]
      return ← walkHyps g' (new ++ rest') c' deep
    if deep && isJoinOr d then
      let subs ← g.cases h
      let mut out := []
      for sg in subs do
        let rest' := mapPending sg.subst rest
        let mut c' := c.mapSubst sg.subst
        let mut new := []
        if let some (Lean.Expr.fvar hv) := sg.fields[0]? then
          new := [(hv, `h)]
          c' := c'.addOwn [hv]
        out := out ++ (← walkHyps sg.mvarId (new ++ rest') c' deep)
      return out
    walkHyps g rest c deep

/-- Split the goal of `g` into its obligations. -/
partial def walkGoal (g : MVarId) (c : WalkCtx) (deep : Bool) :
    MetaM (List (MVarId × WalkCtx)) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let ty := ty.cleanupAnnotations
  if isMarker ty ``InProc 2 then
    let name := (strLit? (ty.getArg! 0)).getD ""
    let g' ← g.replaceTargetDefEq ty.appArg!
    return ← walkGoal g' { c with proc := Name.mkSimple name, body := true } deep
  let c' := { c with body := true }
  if isMarker ty ``At 3 then
    let some kind := strLit? (ty.getArg! 0) |
      return ← walkGoal (← g.replaceTargetDefEq ty.appArg!) c' deep
    let some k ← natLit? (ty.getArg! 1) |
      return ← walkGoal (← g.replaceTargetDefEq ty.appArg!) c' deep
    let g' ← g.replaceTargetDefEq ty.appArg!
    return ← walkGoal g'
      { c' with regions := (kindName kind k, c.leaf) :: c.regions, leaf := .anonymous } deep
  if isMarker ty ``Rest 1 then
    let g' ← g.replaceTargetDefEq ty.appArg!
    let c' := match c.regions with
      | (_, saved) :: rs => { c' with regions := rs, leaf := saved }
      | [] => c'
    return ← walkGoal g' c' deep
  if isMarker ty ``Lbl 2 then
    let tag := (strLit? (ty.getArg! 0)).getD ""
    let g' ← g.replaceTargetDefEq ty.appArg!
    let c' := if tag.isEmpty then c' else { c' with leaf := Name.str c.leaf tag }
    return ← walkGoal g' c' deep
  if isMarker ty ``Hyp 3 || isMarker ty ``Join 3 || isMarker ty ``CallFrame 1 then
    return ← walkGoal (← g.replaceTargetDefEq ty.appArg!) c' deep
  -- a compound obligation that is literally a hypothesis (an invariant
  -- conjunct carried unchanged to a cut, say) is closed whole, before
  -- splitting makes it unrecognisable
  if (ty.isAppOfArity ``And 2 || ty.isForall) && (← g.assumptionCore) then
    return []
  if ty.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    -- a conjunction before anything was introduced is that of the
    -- procedures (`ProcsVC`); after, it is the body's
    let c' := if c.own.isEmpty then c else c'
    let mut out := []
    for g' in gs do
      out := out ++ (← walkGoal g' c' deep)
    return out
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return []
  if ty.isForall then
    let .forallE n d body _ := ty | unreachable!
    if ← isProp d then
      let named ← hypName? d
      -- before the body: the entry state's hypothesis and the precondition
      let base := match named with
        | some n => n
        | none =>
          if d.cleanupAnnotations.isAppOfArity ``IsEntryState 2 then `hentry
          else if c.body then `h else `hpre
      let c := if named.isSome then c' else c
      let name := (← getLCtx).getUnusedName base
      let (h, g') ← g.intro name
      let gs ← walkHyps g' [(h, base)] (c.addOwn [h]) deep
      let mut out := []
      for (g'', c'') in gs do
        out := out ++ (← walkGoal g'' c'' deep)
      return out
    else
      let mut base := n.eraseMacroScopes
      if d.isConstOf ``State && body.isForall then
        let .forallE _ d' _ _ := body | unreachable!
        if let some sn ← (withLocalDeclD n d fun x => stateName? (d'.instantiate1 x)) then
          base := sn
      let name := (← getLCtx).getUnusedName base
      let (x, g') ← g.intro name
      let mut c := c.addOwn [x]
      -- a scalar bound before the body: a variable of the precondition
      if !c.body && (← isScalar d) then c := { c with keep := x :: c.keep }
      return ← walkGoal g' c deep
  g.setTag c.tag
  return [(g, c)]
end

/-- `simp only [lemmas]` (the simp call `stx`, elaborated in `g`'s
    context) at the hypotheses `hs` of `g` that are still there and are
    propositions, and at its target if `target`: the goal left (`none`:
    closed) and the hypotheses it replaced, `(old, new)`. -/
def simpOnlyAt (g : MVarId) (stx : Syntax) (hs : List FVarId) (target : Bool) :
    TacticM (Option MVarId × List (FVarId × FVarId)) := do
  setGoals [g]
  let r ← g.withContext <| mkSimpContext stx (eraseLocal := false)
  let mut g := g
  let mut ren : List (FVarId × FVarId) := []
  for h in hs do
    let ok ← g.withContext do
      if !(← getLCtx).contains h then return false
      isProp (← h.getType)
    unless ok do continue
    match (← simpLocalDecl g h r.ctx r.simprocs).1 with
    | none => return (none, ren)
    | some (h', g') =>
      g := g'
      if h' != h then ren := (h, h') :: ren
  if target then
    match (← simpTarget g r.ctx r.simprocs).1 with
    | none => return (none, ren)
    | some g' => g := g'
  return (some g, ren)

/-- Clear the hypotheses among `hs` that are `True`. -/
def clearTrue (g : MVarId) (hs : List FVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for h in hs do
    unless (← getLCtx).contains h do continue
    if (← instantiateMVars (← h.getType)).isConstOf ``True then
      g ← g.tryClear h
  return g

/-- The frame hypotheses `frames` still in `g`, as `simp` arguments (with
    the lemmas that evaluate a read of an updated state, which a frame's
    value side may bring in); none when there is no frame. -/
def frameLemmas (g : MVarId) (frames : List FVarId) :
    TacticM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) := g.withContext do
  let lctx ← getLCtx
  let fr := (frames.filter lctx.contains).eraseDups
  if fr.isEmpty then return #[]
  let ids ← fr.toArray.mapM fun h => do
    let t ← Term.exprToSyntax (mkFVar h)
    `(Lean.Parser.Tactic.simpLemma| $t:term)
  let ids := ids ++ #[← `(Lean.Parser.Tactic.simpLemma| upd),
    ← `(Lean.Parser.Tactic.simpLemma| Var.mk.injEq),
    ← `(Lean.Parser.Tactic.simpLemma| GVar.mk.injEq),
    ← `(Lean.Parser.Tactic.simpLemma| GAVar.mk.injEq),
    ← `(Lean.Parser.Tactic.simpLemma| String.reduceEq),
    ← `(Lean.Parser.Tactic.simpLemma| ite_true), ← `(Lean.Parser.Tactic.simpLemma| ite_false)]
  -- a call frame is a conditional equation (`∀ g, ¬ g = "x" → …`): the
  -- lemmas that decide its side condition on a concrete name
  let mut conditional := false
  for h in fr do
    if (← instantiateMVars (← h.getType)).isForall then conditional := true
  if !conditional then return ids
  return ids ++ #[← `(Lean.Parser.Tactic.simpLemma| List.mem_cons),
    ← `(Lean.Parser.Tactic.simpLemma| List.not_mem_nil),
    ← `(Lean.Parser.Tactic.simpLemma| or_false),
    ← `(Lean.Parser.Tactic.simpLemma| or_self),
    ← `(Lean.Parser.Tactic.simpLemma| not_false_eq_true)]

/-- Close a frame obligation: a slot unchanged, by reflexivity, a
    hypothesis, or rewriting with the frame hypotheses `frames`. -/
def closeFrame (g : MVarId) (frames : List FVarId) : TacticM Bool := do
  let s ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| first
      | rfl
      | assumption
      | (simp only [State.updLocal, State.updGVar, State.updArr, upd, Var.mk.injEq,
          GVar.mk.injEq, GAVar.mk.injEq, String.reduceEq, ite_true, ite_false] at ⊢
         first | rfl | assumption | done)))
    if (← getUnsolvedGoals).isEmpty then return true
    s.restore
  catch _ => s.restore
  -- rewrite with the frame hypotheses
  try
    setGoals [g]
    let ids ← frameLemmas g frames
    if ids.isEmpty then
      s.restore
      return false
    evalTactic (← `(tactic| (simp only [$ids,*] at ⊢; done)))
    if (← getUnsolvedGoals).isEmpty then return true
    s.restore
  catch _ => s.restore
  return false

/-- Rewrite with the frame hypotheses (a slot of the current state to
    its value in the entry state) in the goal and the other hypotheses
    of the walk, so that unchanged slots are stated about the entry
    state only. -/
def rewriteFrames (g : MVarId) (c : WalkCtx) : TacticM (List MVarId) := do
  let ids ← frameLemmas g c.frames
  if ids.isEmpty then return [g]
  let others := c.own.filter (!c.frames.contains ·)
  let s ← saveState
  try
    let (r, ren) ← simpOnlyAt g (← `(tactic| simp only [$ids,*])) others true
    let some g' := r | return []
    -- drop what became `True` (an invariant restating a frame)
    return [← clearTrue g' ((c.rename ren).own.filter (!c.frames.contains ·))]
  catch _ =>
    s.restore
    return [g]

/-- Split, then evaluate parameter bindings and local reads in the
    hypotheses the walk introduced and the goal; close the frame
    obligations. -/
def vcSplitRun (deep : Bool) : TacticM Unit := do
  let gs ← getGoals
  let mut walked := []
  for g in gs do
    walked := walked ++ (← g.withContext (walkGoal g {} deep))
  let stx ← `(tactic| simp only [assignParams, LHL.Lib.assignParams_cons', upd, Var.mk.injEq,
    GVar.mk.injEq, GAVar.mk.injEq, String.reduceEq, ite_true, ite_false, true_and, and_true,
    List.cons.injEq, State.lv, State.gv, State.arr, GlobalState.gv, GlobalState.arr,
    List.headD_cons, List.tail_cons, headD_eq_getD, getD_tail, LHL.Lib.getD_nil,
    LHL.Lib.getD_cons_zero, LHL.Lib.getD_cons_succ, Nat.reduceAdd])
  let mut left := []
  for (g, c) in walked do
    if ← g.isAssigned then continue
    let s ← saveState
    let (g, c) ← try
        let (r, ren) ← simpOnlyAt g stx c.own true
        match r with
        | none => pure (none, c)
        | some g' =>
          let c := c.rename ren
          pure (some (← clearTrue g' c.own), c)
      catch _ =>
        s.restore
        pure (some g, c)
    let some g := g | continue
    let tag ← g.getTag
    if tag.components.contains `frame then
      if ← closeFrame g c.frames then continue
    left := left ++ [(g, c)]
  let mut res := []
  for (g, c) in left do
    res := res ++ (← rewriteFrames g c)
  setGoals res

end Walk

/-! ## `vc_entry`: the entry state's facts -/

section Entry
open Lean Meta Elab Tactic

/-- The elements of a list literal (after unfolding), or `none`. -/
partial def listLit? (e : Lean.Expr) : MetaM (Option (List Lean.Expr)) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    return (← listLit? e.appArg!).map (e.appFn!.appArg! :: ·)
  return none

/-- `hlen_a : (σ₀.glob.arrs a).length = v.toNat` for the array `ga` of
    `prog` declared with the size `e`, when `e` evaluates on `σ₀` to `v`
    (`entry_length`), else `none`. -/
def lengthFact (prog σ₀ h ga e : Lean.Expr) : MetaM (Option Hypothesis) := do
  let lhs := mkApp2 (mkConst ``findSize) (mkApp (mkConst ``Program.arrays) prog) ga
  let rhs ← mkAppM ``Option.some #[e]
  unless ← isDefEq lhs rhs do return none
  let v ← mkFreshExprMVar (mkConst ``Int)
  let ev := mkApp2 (mkConst ``evalExpr) e σ₀
  let ok ← mkAppOptM ``Except.ok #[mkConst ``Fault, mkConst ``Int, v]
  unless ← isDefEq ev ok do return none
  let v ← instantiateMVars v
  if v.hasMVar then return none
  let ok ← instantiateMVars ok
  let hs ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
  let hv ← mkExpectedTypeHint (← mkEqRefl ok) (← mkEq ev ok)
  let pf := mkAppN (mkConst ``LHL.Lib.entry_length) #[prog, σ₀, h, ga, e, hs, v, hv]
  let ty ← instantiateMVars (← inferType pf)
  let ga' ← whnfD ga
  let nm := match ga'.isAppOfArity ``GAVar.mk 1, strLit? ga'.appArg! with
    | true, some s => Name.mkSimple s!"hlen_{s}"
    | _, _ => `hlen
  return some { userName := nm, type := ty, value := pf }

/-- `g` without the entry hypothesis `h` when every declared array of
    `prog` has its length fact (`hlen_a`) in `g`. -/
def entryCleared (g : MVarId) (h : FVarId) (prog : Lean.Expr) : MetaM MVarId := g.withContext do
  let some arrs ← listLit? (mkApp (mkConst ``Program.arrays) prog) | return g
  let lctx ← getLCtx
  for a in arrs do
    let a ← whnfD a
    unless a.isAppOfArity ``Prod.mk 4 do return g
    let ga ← whnfD (a.getArg! 2)
    let some s := (if ga.isAppOfArity ``GAVar.mk 1 then strLit? ga.appArg! else none) | return g
    unless (lctx.findFromUserName? (Name.mkSimple s!"hlen_{s}")).isSome do return g
  g.tryClear h

/-- In `g`, from the hypothesis `IsEntryState prog σ₀` (found by its
    type): add `hloc : ∀ x, σ₀.loc x = 0` and, for each array of
    `prog.arrays` whose size evaluates on `σ₀`, `hlen_a :
    (σ₀.glob.arrs "a").length = v.toNat`; clear the entry hypothesis when
    every declared array got its length.  `g` unchanged if there is no
    such hypothesis. -/
def entryFacts (g : MVarId) (clear : Bool := true) : MetaM MVarId := g.withContext do
  let some d ← (← getLCtx).findDeclM? fun d => do
      if d.isImplementationDetail then return none
      let t := (← instantiateMVars d.type).cleanupAnnotations
      return if t.isAppOfArity ``IsEntryState 2 then some d else none
    | return g
  let t := (← instantiateMVars d.type).cleanupAnnotations
  let prog := t.getArg! 0
  let σ₀ := t.getArg! 1
  let h := d.toExpr
  let loc := mkAppN (mkConst ``entry_loc_apply) #[prog, σ₀, h]
  let locTy ← inferType loc
  -- the facts are there already (`vc_intros` added them): only clear
  if ← (← getLCtx).anyM fun d => return !d.isImplementationDetail && d.type == locTy then
    return ← if clear then entryCleared g d.fvarId prog else pure g
  let mut hyps : Array Hypothesis :=
    #[{ userName := (← getLCtx).getUnusedName `hloc, type := locTy, value := loc }]
  let mut all := true
  match ← listLit? (mkApp (mkConst ``Program.arrays) prog) with
  | none => all := false
  | some arrs =>
    for a in arrs do
      let a ← whnfD a
      unless a.isAppOfArity ``Prod.mk 4 do
        all := false
        continue
      match ← lengthFact prog σ₀ h (a.getArg! 2) (a.getArg! 3) with
      | some r =>
        let n := (← getLCtx).getUnusedName r.userName
        hyps := hyps.push { r with userName := n }
      | none => all := false
  let (_, g) ← g.assertHypotheses hyps
  if all && clear then g.tryClear d.fvarId else return g

/-- On every goal with a hypothesis `IsEntryState prog σ₀` (`hentry`
    after `vc_split`/`vc_intros`; found by its type): add `hloc : ∀ x,
    σ₀.loc x = 0` and, for every declared array `(a, e)` of `prog`
    whose size `e` evaluates on `σ₀` to `v`, `hlen_a :
    (σ₀.glob.arrs "a").length = v.toNat`; the entry hypothesis is
    cleared when every array got its length (it says nothing more about
    declared arrays). -/
elab "vc_entry" : tactic => do
  let mut out := []
  for g in ← getGoals do
    if ← g.isAssigned then continue
    out := out ++ [← entryFacts g]
  setGoals out
/-- Number the goals that share a tag, in order: `c1.tag`, `c2.tag`, …
    (in front, so that `case tag` and `case` of any suffix of `tag` still
    find them, in order). -/
def numberTags (gs : List MVarId) : MetaM Unit := do
  let tags ← gs.mapM (·.getTag)
  let mut seen : List (Name × Nat) := []
  for (g, t) in gs.zip tags do
    if (tags.filter (· == t)).length > 1 then
      let i := (seen.lookup t).getD 0 + 1
      seen := (t, i) :: seen.filter (·.1 != t)
      g.setTag (Name.mkSimple s!"c{i}" ++ t)

/-- The split, then the entry state's facts (`entryFacts`, keeping the
    entry hypothesis), then unique tags. -/
def vcSplitAll (deep : Bool) : TacticM Unit := do
  vcSplitRun deep
  let mut out := []
  for g in ← getGoals do
    if ← g.isAssigned then continue
    out := out ++ [← entryFacts g (clear := false)]
  numberTags out
  setGoals out

/-- Split the goal into one goal per obligation, named after its program
    position, with hypotheses named after their origin (equations about
    a state just introduced are substituted, frames split by slot); then
    evaluate parameter bindings and local reads, and close the frame
    obligations.  The entry state's facts are added as by `vc_entry`
    (`hloc`, `hlen_a`; `hentry` stays, printed `IsEntryState ⋯ σ₀`).
    Goals that share a tag are numbered `c1.tag`, `c2.tag`, … -/
elab "vc_split" : tactic => vcSplitAll false

/-- `vc_split`, also taking apart every hypothesis: conjunctions
    (`inv1_1`, `inv1_2`, …), existentials, and the disjunction of an
    uncut conditional's join (the goal splits, qualified
    `ifk_then`/`ifk_else`). -/
elab "vc_intros" : tactic => vcSplitAll true

end Entry

section Delab
open Lean PrettyPrinter Delaborator SubExpr

/-- An entry hypothesis about an unfolded program prints as
    `IsEntryState ⋯ σ₀` (the program is the task's, and `vc_entry` has
    taken from it what the proof needs); about a named program, as is. -/
@[delab app.LHL.IsEntryState]
def delabIsEntryState : Delab := do
  let e ← getExpr
  guard <| e.getAppNumArgs == 2
  let p := e.appFn!.appArg!
  guard !(p.isConst || p.isFVar || p.isMVar)
  let f ← withAppFn (withAppFn delab)
  let σ ← withAppArg delab
  `($f ⋯ $σ)

end Delab

/-! ## `vc_arith` -/

/-- The heartbeat budget (thousands, as `maxHeartbeats`) of each `grind`
    call of `vc_arith`; `0` disables `grind`. -/
register_option vc.grindHeartbeats : Nat := {
  defValue := 3000
  descr := "heartbeats (thousands) for each grind call of vc_arith; 0 disables grind"
}

section Arith
open Lean Meta Elab Tactic

/-- Run `tac` on `g` alone, within `hb` thousand heartbeats (`0`: the
    ambient limit); the goals left, or `none` (state restored) if it
    failed or ran out. -/
def tryOn (g : MVarId) (tac : TSyntax `tactic) (hb : Nat := 0) :
    TacticM (Option (List MVarId)) := do
  let s ← saveState
  let run : TacticM (List MVarId) := Term.withoutErrToSorry do
    setGoals [g]
    evalTactic tac
    getUnsolvedGoals
  let r ← tryCatchRuntimeEx
    (some <$> (if hb == 0 then run else
      withCurrHeartbeats <| withTheReader Core.Context
        (fun c => { c with maxHeartbeats := hb * 1000 }) run))
    (fun _ => pure none)
  if r.isNone then s.restore
  return r

/-- `g` without its `IsEntryState` hypotheses. -/
def clearEntry (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).cleanupAnnotations.isAppOfArity ``IsEntryState 2 then
      g ← g.tryClear d.fvarId
  return g

/-- The conjuncts of `g`'s goal, each a goal tagged after `g`. -/
partial def splitGoal (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  match_expr t with
  | And a b =>
    let tag ← g.getTag
    let g₁ ← mkFreshExprSyntheticOpaqueMVar a tag
    let g₂ ← mkFreshExprSyntheticOpaqueMVar b tag
    g.assign (mkApp4 (mkConst ``And.intro) a b g₁ g₂)
    return (← splitGoal g₁.mvarId!) ++ (← splitGoal g₂.mvarId!)
  | True =>
    g.assign (mkConst ``True.intro)
    return []
  | _ => return [g]

/-- Close what arithmetic closes, conjunct by conjunct: `assumption`,
    `rfl`, `omega`, then `grind` within `vc.grindHeartbeats` thousand
    heartbeats per conjunct.  `grind` gets the shared read-after-store
    lemmas of `LHL/Lib/Data.lean` (`LHL.Lib.getD_set_toNat`, `getD_set`,
    `length_set`) and the lemmas in brackets: `vc_arith
    [LHL.Lib.sum_take_succ, LHL.Lib.toNat_add_one]` (the rest of the
    shared list library: `sum_set`, `count_set`, `take_set`,
    `count_take_succ`, `getD_take`, `swap_perm`, …).  Each conjunct gets
    the same budget whatever the others cost; a conjunct whose `grind`
    needs about the whole budget can be closed or left depending on the
    text before it (fresh-name order) and on the elaboration mode.  What
    is left stays, one goal
    per conjunct; a goal split into several conjuncts leaves `c1.tag`,
    `c2.tag`, … after their position. -/
syntax "vc_arith" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| vc_arith $[[$xs,*]]?) => do
  let extra : Array (TSyntax `Lean.Parser.Tactic.grindParam) ← (xs.map (·.getElems) |>.getD #[]).mapM
    fun t => `(Lean.Parser.Tactic.grindParam| $t:term)
  let hb := vc.grindHeartbeats.get (← getOptions)
  let mut out : List MVarId := []
  let grindTac ← `(tactic| grind [LHL.Lib.getD_set_toNat, LHL.Lib.getD_set, LHL.Lib.length_set,
    $extra,*])
  for g in ← getGoals do
    if ← g.isAssigned then continue
    let tag ← g.getTag
    let parts ← splitGoal g
    let mut left : List (Nat × MVarId) := []
    let mut i := 0
    for p in parts do
      i := i + 1
      let mut closed := false
      let s ← saveState
      -- the entry hypothesis is the whole program: out of `grind`'s sight
      let q ← clearEntry p
      for tac in [← `(tactic| assumption), ← `(tactic| rfl), ← `(tactic| omega)] do
        if let some [] ← tryOn q tac then
          closed := true
          break
      if !closed && hb != 0 then
        if let some [] ← tryOn q grindTac hb then closed := true
      if !closed then
        s.restore
        left := left ++ [(i, p)]
    if parts.length > 1 then
      for (k, p) in left do p.setTag (Name.mkSimple s!"c{k}" ++ tag)
    out := out ++ left.map (·.2)
  setGoals out

end Arith

end LHL.Vcgen
