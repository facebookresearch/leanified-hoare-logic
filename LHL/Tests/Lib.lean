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
  Tests of the shared library (`LHL/Lib/Data.lean`, `LHL/Lib/Eval.lean`,
  `Contract.framed` in `LHL/Logic/Tables.lean`): each lemma family used on
  concrete and symbolic cases, every bit-vector lemma at least once
  through `rw`/`simp only`, an `assignParams` over a symbolic argument
  list, `entry_lengths` on a small concrete program.  Closed by the
  kernel only (`decide` on small closed facts, `omega`, `rfl`); no
  `native_decide`.
-/
import LHL.Logic.Tables
import LHL.Notation
import Lean

namespace LHL.Tests.Lib

open LHL LHL.Lib

/-! ## Arrays -/

example (l : List Int) (i j : Nat) (v : Int) (hi : i < l.length) (hij : i ≠ j) :
    (l.set i v)[i]?.getD 0 = v ∧ (l.set i v)[j]?.getD 0 = l[j]?.getD 0 :=
  ⟨getD_set_self hi, getD_set_ne hij⟩

example : ([3, 1, 4] : List Int).set 1 7 = [3, 7, 4] := by decide

example (l : List Int) (i : Int) (v : Int) (hi : 0 ≤ i) (hl : i.toNat < l.length) :
    (l.set i.toNat v)[i.toNat]?.getD 0 = v := by
  rw [getD_set_toNat hi hi]; simp [hl]

example (l : List Int) (i : Nat) (v : Int) : (l.set i v).length = l.length := length_set

example (l : List Int) (i : Nat) : l.set i (l[i]?.getD 0) = l := set_getD_self

example (l : List Int) (i : Nat) (v w : Int) : (l.set i v).set i w = l.set i w := set_set_same

example (l : List Int) (v w : Int) : (l.set 0 v).set 2 w = (l.set 2 w).set 0 v :=
  set_comm (by decide)

example (l : List Int) (h : l.length = 3) : l[5]?.getD 0 = 0 := getD_of_le_length (by omega)

example (l : List Int) (x : Int) (h : x ∈ l) : ∃ i, i < l.length ∧ l[i]?.getD 0 = x :=
  mem_iff_getD.mp h

example (l : List Int) (h : 0 < l.length) : l[0]?.getD 0 ∈ l := getD_mem h

example (l₁ l₂ : List Int) (h : l₁.length = l₂.length)
    (hr : ∀ i, i < l₁.length → l₁[i]?.getD 0 = l₂[i]?.getD 0) : l₁ = l₂ := ext_getD h hr

/-- A store changes the sum by the difference (symbolic). -/
example (l : List Int) (i : Nat) (v : Int) (h : i < l.length) :
    (l.set i v).sum = l.sum - l[i]?.getD 0 + v := sum_set h

/-- `sum_set` on a concrete array. -/
example : ([1, 2, 3] : List Int).set 1 10 = [1, 10, 3] ∧ ([1, 10, 3] : List Int).sum = 14 := by
  decide

example (l : List Int) (i : Nat) (v : Int) (h : i < l.length) :
    (l.set i v).count v = l.count v - (if l[i]?.getD 0 = v then 1 else 0) + 1 := by
  rw [count_set h]; simp

example (l : List Int) (v : Int) : (l.set 5 v).take 3 = l.take 3 := take_set_of_le (by decide)

example (l : List Int) (v : Int) : (l.set 1 v).drop 3 = l.drop 3 := drop_set_of_lt (by decide)

example (l : List Int) (v : Int) : (l.set 4 v).drop 1 = (l.drop 1).set 3 v :=
  drop_set_of_le (by decide)

example (l : List Int) (i : Nat) (v : Int) (h : i < l.length) :
    (l.set i v).reverse = l.reverse.set (l.length - 1 - i) v := reverse_set h

example (l : List Int) (i : Nat) : (l.map (· * 2))[i]?.getD 0 =
    if i < l.length then l[i]?.getD 0 * 2 else 0 := getD_map _

example (l : List Int) (n i : Nat) :
    (l.take n)[i]?.getD 0 = if i < n then l[i]?.getD 0 else 0 := getD_take

example (l : List Int) (n i : Nat) : (l.drop n)[i]?.getD 0 = l[n + i]?.getD 0 := getD_drop

example : (List.replicate 3 (7 : Int))[1]?.getD 0 = 7 := by rw [getD_replicate]; decide

example (l₁ l₂ : List Int) : (l₁ ++ l₂)[l₁.length]?.getD 0 = l₂[0]?.getD 0 := by
  rw [getD_append]; simp

example : ([1, 2, 3] : List Int).reverse[0]?.getD 0 = 3 := by
  rw [getD_reverse (by decide)]; rfl

/-- The loop step of a running sum (symbolic). -/
example (l : List Int) (i : Nat) (s : Int) (h : i < l.length) (hs : s = (l.take i).sum) :
    s + l[i]?.getD 0 = (l.take (i + 1)).sum := by
  rw [sum_take_succ h, hs]

example (l : List Int) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).count 0 = (l.take i).count 0 + if l[i]?.getD 0 = 0 then 1 else 0 :=
  count_take_succ h

example (l : List Int) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]?.getD 0] := take_succ_getD h

example (l : List Int) (i j : Nat) (hi : i < l.length) (hj : j < l.length) :
    ((l.set i (l[j]?.getD 0)).set j (l[i]?.getD 0)).Perm l := swap_perm hi hj

example (l : List Int) (h : l.Pairwise (· ≤ ·)) (i j : Nat) (hij : i < j) (hj : j < l.length) :
    l[i]?.getD 0 ≤ l[j]?.getD 0 := pairwise_iff_getD.mp h i j hij hj

/-! ## Indices -/

/-- A read at `i + 1` with an `Int` index, rewritten into `Nat`. -/
example (l : List Int) (i : Int) (hi : 0 ≤ i) :
    l[(i + 1).toNat]?.getD 0 = l[i.toNat + 1]?.getD 0 := by
  rw [toNat_add_one hi]

example (i : Int) (hi : 0 ≤ i) : (i + 3).toNat = i.toNat + 3 := toNat_add_nat hi 3

example (i j : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) : (i + j).toNat = i.toNat + j.toNat :=
  toNat_add hi hj

example (i : Int) (h : 0 < i) : (i - 1).toNat = i.toNat - 1 := toNat_sub_one h

example (i : Int) (h : (2 : Int) ≤ i) : (i - 2).toNat = i.toNat - 2 := toNat_sub_nat h

example (l : List Int) (i : Int) (hi : 0 ≤ i) (h : i < l.length) : i.toNat < l.length :=
  (toNat_lt_iff hi).mpr h

example (i j : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i.toNat = j.toNat) : i = j :=
  (toNat_inj hi hj).mp h

example (n : Nat) : ((n : Int).toNat : Int) = n := by rw [toNat_natCast]

example (i : Int) (hi : 0 ≤ i) : (i.toNat : Int) = i := natCast_toNat hi

/-! ## `upd` -/

example (f : Var → Int) : upd f ⟨"x"⟩ 1 ⟨"x"⟩ = 1 := upd_same

example (f : Var → Int) : upd f ⟨"x"⟩ 1 ⟨"y"⟩ = f ⟨"y"⟩ := upd_other (by decide)

example (f : Var → Int) (a : Var) : upd (upd f a 1) a 2 = upd f a 2 := upd_upd_same

example (f : Var → Int) :
    upd (upd f ⟨"x"⟩ 1) ⟨"y"⟩ 2 = upd (upd f ⟨"y"⟩ 2) ⟨"x"⟩ 1 := upd_comm (by decide)

example (f : Var → Int) (a : Var) : upd f a (f a) = f := upd_eta

example (f : Var → Int) (a b : Var) (v : Int) :
    upd f a v b = if b = a then v else f b := upd_apply

/-! ## Integer operators -/

example (a b : Int) : IntBinOp.add.apply a b = .ok (a + b) := by rw [intBinop_add]
example (a b : Int) : IntBinOp.sub.apply a b = .ok (a - b) := by rw [intBinop_sub]
example (a b : Int) : IntBinOp.mul.apply a b = .ok (a * b) := by rw [intBinop_mul]
example (a : Int) : IntBinOp.div.apply a 2 = .ok (a / 2) := by rw [intBinop_div]; rfl
example (a : Int) : IntBinOp.mod.apply a 0 = .error .moduloByZero := by rw [intBinop_mod]; rfl
example (a : Int) : IntUnOp.neg.apply a = -a := by rw [intUnop_neg]
example (a : Int) : IntCmpOp.eq.apply a a = true := by rw [intCmp_eq]; simp
example (a : Int) : IntCmpOp.ne.apply a (a + 1) = true := by
  rw [intCmp_ne]; exact decide_eq_true (by omega)
example (a : Int) : IntCmpOp.lt.apply a (a + 1) = true := by
  rw [intCmp_lt]; exact decide_eq_true (by omega)
example (a : Int) : IntCmpOp.le.apply a a = true := by rw [intCmp_le]; simp
example (a : Int) : IntCmpOp.gt.apply (a + 1) a = true := by
  rw [intCmp_gt]; exact decide_eq_true (by omega)
example (a : Int) : IntCmpOp.ge.apply a a = true := by rw [intCmp_ge]; simp

/-! ## Bit-vector values -/

example (a : Int) : BV.val (BV.ofVal 8 a) = a % 256 := by rw [val_ofVal]; rfl

example (x : BitVec 8) : 0 ≤ BV.val x ∧ BV.val x < 2 ^ 8 := ⟨val_nonneg x, val_lt x⟩

example (x : BitVec 8) : BV.val x = x.toInt % 2 ^ 8 := val_eq_toInt_emod x

example (a : Int) : (BV.ofVal 8 a).toInt = a.bmod 256 := by rw [toInt_ofVal]

example (x : BitVec 16) : BV.ofVal 16 (BV.val x) = x := ofVal_val x

example (a : Int) : BV.ofVal 8 (a % 2 ^ 8) = BV.ofVal 8 a := ofVal_emod

example : BV.ofVal 8 300 = BV.ofVal 8 44 := by rw [ofVal_eq_iff]; decide

example : BV.ofVal 8 256 = 0 := by rw [ofVal_eq_zero_iff]; decide

example : BV.val (BV.ofVal 8 200) = 200 := val_ofVal_of_lt (by decide) (by decide)

example : (BV.ofVal 8 (-5)).toInt = -5 := toInt_ofVal_of_le (by decide) (by decide)

example (a : Int) : (a.bmod (2 ^ 8)) % (2 : Int) ^ 8 = a % 2 ^ 8 := bmod_emod_two_pow a

example : (0 : Int) < 2 ^ 32 := two_pow_pos 32

/-- Each operator, on symbolic operands, by `rw`. -/
example (a : Int) : BvUnOp.neg.apply 8 a = (-a) % 2 ^ 8 := by rw [bvUnop_neg]
example (a : Int) : BvUnOp.not.apply 8 a = 2 ^ 8 - 1 - a % 2 ^ 8 := by rw [bvUnop_not]
example (a b : Int) : BvBinOp.add.apply 32 a b = .ok ((a + b) % 2 ^ 32) := by rw [bvBinop_add]
example (a b : Int) : BvBinOp.sub.apply 32 a b = .ok ((a - b) % 2 ^ 32) := by rw [bvBinop_sub]
example (a b : Int) : BvBinOp.mul.apply 32 a b = .ok ((a * b) % 2 ^ 32) := by rw [bvBinop_mul]
example (a : Int) : BvBinOp.udiv.apply 8 a 0 = .error .divisionByZero := by
  rw [bvBinop_udiv]; simp
example (a : Int) : BvBinOp.urem.apply 8 a 3 = .ok (a % 2 ^ 8 % 3) := by
  rw [bvBinop_urem]; simp
example : BvBinOp.sdiv.apply 8 (-7) 2 = .ok 253 := by rw [bvBinop_sdiv]; rfl
example : BvBinOp.srem.apply 8 (-7) 2 = .ok 255 := by rw [bvBinop_srem]; rfl
example (a b : Int) : BvBinOp.and.apply 8 a b =
    .ok (((a % 2 ^ 8).toNat &&& (b % 2 ^ 8).toNat : Nat) : Int) := by rw [bvBinop_and]
example : BvBinOp.or.apply 8 12 3 = .ok 15 := by rw [bvBinop_or]; rfl
example : BvBinOp.xor.apply 8 12 10 = .ok 6 := by rw [bvBinop_xor]; rfl
example (a : Int) : BvBinOp.and.apply 32 a (2 ^ 8 - 1) = .ok (a % 2 ^ 8) := by
  rw [bvBinop_and_mask (by decide)]
example (a : Int) : BvBinOp.shl.apply 8 a 1 = .ok (a * 2 ^ 1 % 2 ^ 8) := by
  simp only [bvBinop_shl]; rfl
example (a : Int) : BvBinOp.lshr.apply 8 a 1 = .ok (a % 2 ^ 8 / 2 ^ 1) := by
  simp only [bvBinop_lshr]; rfl
example : BvBinOp.ashr.apply 8 200 1 = .ok 228 := by rw [bvBinop_ashr]; rfl

/-- Each comparison, by `rw`. -/
example (a b : Int) : BvCmpOp.eq.apply 8 a b = decide (a % 2 ^ 8 = b % 2 ^ 8) := by
  rw [bvCmp_eq]
example : BvCmpOp.ne.apply 8 1 257 = false := by rw [bvCmp_ne]; decide
example : BvCmpOp.ult.apply 8 (-1) 1 = false := by rw [bvCmp_ult]; decide
example : BvCmpOp.ule.apply 8 3 3 = true := by rw [bvCmp_ule]; decide
example : BvCmpOp.ugt.apply 8 (-1) 1 = true := by rw [bvCmp_ugt]; decide
example : BvCmpOp.uge.apply 8 0 1 = false := by rw [bvCmp_uge]; decide
example : BvCmpOp.slt.apply 8 (-1) 1 = true := by rw [bvCmp_slt]; decide
example : BvCmpOp.sle.apply 8 128 127 = true := by rw [bvCmp_sle]; decide
example : BvCmpOp.sgt.apply 8 1 (-1) = true := by rw [bvCmp_sgt]; decide
example : BvCmpOp.sge.apply 8 (-128) 127 = false := by rw [bvCmp_sge]; decide

/-! ## Evaluation -/

/-- An in-bounds read `a[i + 1]` evaluates to the normal form (symbolic). -/
example (σ : State) (h0 : 0 ≤ σ.loc ⟨"i"⟩)
    (hl : (σ.loc ⟨"i"⟩ + 1).toNat < (σ.glob.arrs ⟨"a"⟩).length) :
    evalExpr (.aread ⟨"a"⟩ (.intBinop .add (.lvar ⟨"i"⟩) (.lit 1))) σ =
      .ok ((σ.glob.arrs ⟨"a"⟩)[(σ.loc ⟨"i"⟩).toNat + 1]?.getD 0) := by
  rw [evalExpr_aread_of_lt (i := σ.loc ⟨"i"⟩ + 1) (by rfl) (by omega) hl, toNat_add_one h0]

example (σ : State) (h : σ.loc ⟨"i"⟩ < 0) :
    evalExpr (.aread ⟨"a"⟩ (.lvar ⟨"i"⟩)) σ = .error .readOutOfBounds :=
  evalExpr_aread_of_neg evalExpr_lvar h

example (σ : State) (h : (σ.glob.arrs ⟨"a"⟩).length ≤ (σ.loc ⟨"i"⟩).toNat) :
    evalExpr (.aread ⟨"a"⟩ (.lvar ⟨"i"⟩)) σ = .error .readOutOfBounds :=
  evalExpr_aread_of_le evalExpr_lvar h

example (σ : State) :
    evalExpr (.aread ⟨"a"⟩ (.intBinop .div (.lit 1) (.lit 0))) σ = .error .divisionByZero :=
  evalExpr_aread_of_error rfl

/-- A bit-vector expression, unfolded one layer at a time. -/
example (σ : State) :
    evalExpr (.bvBinop 8 .add (.lvar ⟨"x"⟩) (.bvLit 8 1)) σ = .ok ((σ.loc ⟨"x"⟩ + 1 % 2 ^ 8) % 2 ^ 8) := by
  simp only [evalExpr_bvBinop, evalExpr_lvar, evalExpr_bvLit, bind_ok, bvBinop_add]

example (σ : State) :
    evalExpr (.bvSCast 8 (.bvCast 8 (.gvar ⟨"g"⟩))) σ =
      .ok ((σ.glob.vars ⟨"g"⟩ % 2 ^ 8).bmod (2 ^ 8)) := by
  simp only [evalExpr_bvSCast, evalExpr_bvCast, evalExpr_gvar, bind_ok]

example (σ : State) :
    evalExpr (.bvUnop 8 .not (.intUnop .neg (.lit 3))) σ = .ok (2 ^ 8 - 1 - (-3) % 2 ^ 8) := by
  simp only [evalExpr_bvUnop, evalExpr_intUnop, evalExpr_lit, bind_ok, intUnop_neg, bvUnop_not]

example (σ : State) :
    evalArgs [.lit 1, .lvar ⟨"x"⟩] σ = .ok [1, σ.loc ⟨"x"⟩] := by
  simp only [evalArgs_cons, evalArgs_nil, evalExpr_lit, evalExpr_lvar, bind_ok]

/-- A short-circuit guard `0 ≤ i && a[i] = 0`: true iff both hold, and the
    read is only evaluated when the left side is true. -/
example (σ : State) :
    evalBExpr (.and (.intCmp .le (.lit 0) (.lvar ⟨"i"⟩))
      (.intCmp .eq (.aread ⟨"a"⟩ (.lvar ⟨"i"⟩)) (.lit 0))) σ = .ok true ↔
      0 ≤ σ.loc ⟨"i"⟩ ∧ (σ.loc ⟨"i"⟩).toNat < (σ.glob.arrs ⟨"a"⟩).length ∧
        (σ.glob.arrs ⟨"a"⟩)[(σ.loc ⟨"i"⟩).toNat]?.getD 0 = 0 := by
  rw [evalBExpr_and_eq_true]
  simp only [evalBExpr_intCmp, evalExpr_lit, evalExpr_lvar, evalExpr_aread, bind_ok, intCmp_le,
    intCmp_eq]
  by_cases h0 : 0 ≤ σ.loc ⟨"i"⟩
  · by_cases hl : (σ.loc ⟨"i"⟩).toNat < (σ.glob.arrs ⟨"a"⟩).length
    · simp only [h0, hl, and_self, ite_true, bind_ok, decide_eq_true_eq, true_and,
        Except.ok.injEq]
    · simp [h0, hl, bind_error]
  · simp [h0]

example (σ : State) (b : BExpr) :
    evalBExpr (.and .ff b) σ = .ok false := evalBExpr_and_of_false evalBExpr_ff

example (σ : State) (b : BExpr) :
    evalBExpr (.or .tt b) σ = .ok true := evalBExpr_or_of_true evalBExpr_tt

example (σ : State) (b : BExpr) : evalBExpr (.or .ff b) σ = evalBExpr b σ :=
  evalBExpr_or_of_false evalBExpr_ff

example (σ : State) (b₁ b₂ : BExpr) :
    evalBExpr (.or b₁ b₂) σ = .ok false ↔
      evalBExpr b₁ σ = .ok false ∧ evalBExpr b₂ σ = .ok false := evalBExpr_or_eq_false

example (σ : State) (b : BExpr) :
    evalBExpr (.not b) σ = .ok true ↔ evalBExpr b σ = .ok false := evalBExpr_not_eq

example (σ : State) (b : BExpr) :
    (∃ v, evalBExpr (.and .tt b) σ = .ok v) ↔ ∃ v, evalBExpr b σ = .ok v := by
  rw [evalBExpr_and_defined]; simp [evalBExpr_tt]

example (σ : State) :
    (∃ v, evalBExpr (.bvCmp 8 .ult (.lit 1) (.lit 2)) σ = .ok v) := by
  simp only [evalBExpr_bvCmp, evalExpr_lit, bind_ok, bvCmp_ult]; exact ⟨_, rfl⟩

/-! ## Calls -/

/-- A two-parameter callee on a symbolic argument list: the parameters
    read the first two arguments (or `0`), every other local reads `0`. -/
example (vs : List Int) :
    assignParams [⟨"x"⟩, ⟨"y"⟩] vs =
      upd (upd (fun _ => 0) ⟨"y"⟩ (vs.tail.headD 0)) ⟨"x"⟩ (vs.headD 0) := by
  rw [assignParams_cons', assignParams_cons', assignParams_nil]

example (vs : List Int) : assignParams [⟨"x"⟩, ⟨"y"⟩] vs ⟨"y"⟩ = vs[1]?.getD 0 :=
  assignParams_getElem (xs := [⟨"x"⟩, ⟨"y"⟩]) (k := 1) (by decide) (by decide)

example (vs : List Int) : assignParams [⟨"x"⟩, ⟨"y"⟩] vs ⟨"t"⟩ = 0 :=
  assignParams_of_not_mem (by decide)

example (γ : GlobalState) (vs : List Int) :
    (calleeEntry γ ⟨[⟨"x"⟩], [], .skip⟩ vs).loc ⟨"x"⟩ = vs.headD 0 := by
  rw [calleeEntry_loc, assignParams_cons', upd_same]

example (γ : GlobalState) (p : Proc) (vs : List Int) : (calleeEntry γ p vs).glob = γ :=
  calleeEntry_glob γ p vs

/-! ## Entry states -/

/-- Two arrays: `a` of size 10, `b` of size `n`. -/
def twoArrays : Program :=
  { ints := [⟨"n"⟩]
    arrays := [(⟨"a"⟩, .lit 10), (⟨"b"⟩, .gvar ⟨"n"⟩)]
    procs := [(⟨"main"⟩, ⟨[], [], .skip⟩)]
    main := ⟨"main"⟩ }

example (σ₀ : State) (h : IsEntryState twoArrays σ₀) :
    (σ₀.glob.arrs ⟨"a"⟩).length = 10 ∧
      (σ₀.glob.arrs ⟨"b"⟩).length = (σ₀.glob.vars ⟨"n"⟩).toNat := by
  have hl := entry_lengths h (by decide)
  simp only [twoArrays, ArrayLengths, sizeVal, evalExpr] at hl
  exact ⟨hl.1, hl.2.1⟩

example (σ₀ : State) (h : IsEntryState twoArrays σ₀) : σ₀.loc ⟨"i"⟩ = 0 := by
  rw [entry_loc h]

example (σ₀ : State) (h : IsEntryState twoArrays σ₀) : (σ₀.glob.arrs ⟨"a"⟩).length = 10 :=
  entry_length h (e := .lit 10) (by decide) rfl

example (σ₀ : State) (h : IsEntryState twoArrays σ₀) : (σ₀.glob.arrs ⟨"c"⟩).length = 0 :=
  entry_length_of_none h (by decide)

/-! ## Framed contracts -/

/-- A contract that writes only `g`: its framed post keeps `h` and every
    array. -/
example (c : Contract) (i : InitialState) (e : Exit)
    (hp : (c.framed [⟨"g"⟩] []).post i e) :
    c.post i e ∧ e.state.glob.vars ⟨"h"⟩ = i.1.vars ⟨"h"⟩ ∧
      e.state.glob.arrs ⟨"a"⟩ = i.1.arrs ⟨"a"⟩ :=
  ⟨Contract.post_of_framed hp, Contract.framed_var hp (by decide),
    Contract.framed_arr hp (by simp)⟩

example (c : Contract) : (c.framed [] []).pre = c.pre := Contract.framed_pre _ _ _

example (c : Contract) (i : InitialState) (σ : State) (hp : c.post i (.ok σ))
    (hg : σ.glob = i.1) : (c.framed [] []).post i (.ok σ) :=
  Contract.framed_post_of hp (fun g _ => by rw [Exit.state, hg]) (fun a _ => by rw [Exit.state, hg])

example (c : Contract) (i : InitialState) (e : Exit) (hp : (c.framed [] []).post i e) :
    (c.framed [⟨"g"⟩] [⟨"a"⟩]).post i e :=
  Contract.framed_mono (by simp) (by simp) hp

example (c : Contract) (i : InitialState) (e : Exit) :
    (c.framed [] []).post i e ↔
      c.post i e ∧ (∀ g, g ∉ ([] : List GVar) → e.state.glob.vars g = i.1.vars g) ∧
        (∀ a, a ∉ ([] : List GAVar) → e.state.glob.arrs a = i.1.arrs a) :=
  Contract.framed_post

end LHL.Tests.Lib

/-! ## Axioms

Every theorem of `LHL.Lib.Data`, `LHL.Lib.Eval` and the `Contract.framed`
lemmas depends on the standard axioms only. -/

open Lean Elab Command in
elab "#lib_axioms" : command => do
  let env ← getEnv
  let mods := #[`LHL.Lib.Data, `LHL.Lib.Eval, `LHL.Logic.Tables]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if let some idx := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[idx.toNat]!
        if mods.contains m && (← findDeclarationRanges? n).isSome then names := names.push n
  let mut axs : Array Name := #[]
  for n in names do
    for a in ← liftCoreM (collectAxioms n) do
      unless axs.contains a do axs := axs.push a
  logInfo m!"{names.size} theorems; axioms used: \
    {(axs.map toString).qsort (· < ·) |>.toList}"

/--
info: 179 theorems; axioms used: [Classical.choice, Quot.sound, propext]
-/
#guard_msgs in
#lib_axioms
