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
  Opsem reference proofs, arrays and bit-vectors: `write32` against its
  `Contract` (four in-bounds stores of shifted bytes), and `main` of
  `bytesProg`: `write32` through its contract, `read32` by its body, and
  the assertion that the value reads back.

  In scope: `LHL.Core` and `LHL.Notation` only (the program comes from
  `LHL.Examples.Programs`).  The bit-vector arithmetic, the evaluation of
  the stored values and two inversion lemmas (`store_inv`, `seq_det`) are
  proved here.
-/
import LHL.Examples.Programs

namespace LHL.Opsem.Examples.Bytes

open LHL LHL.Examples

attribute [local simp] calleeEntry assignParams Program.table tableOf findProc write32 read32

/-! ### Bit-vector arithmetic (no semantics) -/

theorem val_ofVal (w : Nat) (v : Int) : BV.val (BV.ofVal w v) = v % 2 ^ w := by
  simp only [BV.val, BV.ofVal, BitVec.toNat_ofInt]
  have : (0 : Int) ≤ v % ((2 ^ w : Nat) : Int) :=
    Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos w)))
  rw [Int.toNat_of_nonneg this]
  simp

theorem val_lshr (w : Nat) (v : Int) (s : Nat) (h0 : 0 ≤ v) (h1 : v < 2 ^ w) :
    BV.val (BV.ofVal w v >>> s) = v / 2 ^ s := by
  simp only [BV.val, BV.ofVal, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt,
    Nat.shiftRight_eq_div_pow]
  have hv : v % ((2 ^ w : Nat) : Int) = v := Int.emod_eq_of_lt h0 (by exact_mod_cast h1)
  rw [hv]
  obtain ⟨n, rfl⟩ : ∃ n : Nat, v = n := ⟨v.toNat, by omega⟩
  simp

/-- The four cells `write32` sets read back as its bytes. -/
theorem write32Mem_get (mem : List Int) (p v : Int) (hp : 0 ≤ p)
    (hlen : p + 4 ≤ mem.length) (k : Nat) (hk : k < 4) :
    (write32Mem mem p v)[(p + k).toNat]? = some (byteOf v k) := by
  have h1 : (p + 1).toNat = p.toNat + 1 := by omega
  have h2 : (p + 2).toNat = p.toNat + 2 := by omega
  have h3 : (p + 3).toNat = p.toNat + 3 := by omega
  have hk' : (p + k).toNat = p.toNat + k := by omega
  have hl : p.toNat + 3 < mem.length := by omega
  rw [hk']
  simp only [write32Mem, h1, h2, h3]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [List.getElem?_set, hl] <;> omega

/-! ### Evaluation of the stored values -/

theorem eval_byte0 (σ : State) :
    evalExpr (BV.cast 8 (V "v")) σ = .ok (byteOf (σ.loc "v") 0) := by
  simp [evalExpr, val_ofVal, byteOf]

theorem eval_byte (σ : State) (s : Nat) (hs : s < 32) (h0 : 0 ≤ σ.loc "v")
    (h1 : σ.loc "v" < 2 ^ 32) :
    evalExpr (BV.cast 8 (BV.lshr 32 (V "v") (.lit s))) σ =
      .ok ((σ.loc "v" / 2 ^ s) % 256) := by
  have hs' : (BV.ofVal 32 (s : Int)).toNat = s := by
    simp [BV.ofVal]; omega
  simp only [evalExpr, BvBinOp.apply, hs', val_lshr 32 _ s h0 h1, val_ofVal]
  rfl

/-- Inversion of an in-bounds store whose operands evaluate. -/
theorem store_inv {F : ProcTable} {σ : State} {ga : GAVar} {idx val : Expr} {i v : Int}
    (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v)
    (h0 : 0 ≤ i) (hlt : i.toNat < (σ.glob.arrs ga).length) :
    ∀ o, BigStep F (.store ga idx val) σ o →
      o = .ok (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))) := by
  intro o h
  cases h with
  | store_ok hi' hv' _ _ => rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'; rfl
  | store_oob hi' hv' hn => rw [hi] at hi'; cases hi'; exact absurd ⟨h0, hlt⟩ hn
  | store_err_idx hi' => rw [hi] at hi'; cases hi'
  | store_err_val hi' hv' => rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'

/-- Inversion of `c₁ ;; c₂` when every run of `c₁` falls through to `σ'`. -/
theorem seq_det {F : ProcTable} {c₁ c₂ : Cmd} {σ σ' : State} {o : Except Fault Exit}
    (h₁ : ∀ o, BigStep F c₁ σ o → o = .ok (.ok σ')) (h : BigStep F (.seq c₁ c₂) σ o) :
    BigStep F c₂ σ' o := by
  cases h with
  | seq_err h => cases h₁ _ h
  | seq_ret h => cases h₁ _ h
  | seq_ok h h₂ => cases h₁ _ h; exact h₂

/-! ### `write32` against its contract -/

theorem write32_holds : ProcHolds write32Spec bytesProg.table "write32" := by
  refine ⟨write32, rfl, ?_⟩
  rintro ⟨γ, vs⟩ - ⟨p, v, rfl, hp0, hplen, hv0, hv1⟩ o h
  simp only [GlobalState.arr] at hplen
  have hb : ∀ s : Nat, s < 32 → ∀ σ : State, σ.loc "v" = v →
      evalExpr (BV.cast 8 (BV.lshr 32 (V "v") (.lit s))) σ = .ok ((v / 2 ^ s) % 256) := by
    intro s hs σ hσ
    rw [eval_byte σ s hs (by omega) (by omega), hσ]
  have hidx : ∀ (σ : State) (k : Int), σ.loc "p" = p →
      evalExpr (V "p" + .lit k) σ = .ok (p + k) := by
    intro σ k hσ; simp [evalExpr, IntBinOp.apply, hσ]
  -- the four stores, each in bounds
  have h := seq_det (store_inv (idx := V "p") (i := p) rfl (eval_byte0 _) hp0 (by simp; omega)) h
  have h := seq_det (store_inv (i := p + 1) (hidx _ 1 (by simp [State.updArr, upd]))
    (hb 8 (by omega) _ (by simp [State.updArr, upd])) (by omega)
    (by simp [State.updArr, upd]; omega)) h
  have h := seq_det (store_inv (i := p + 2) (hidx _ 2 (by simp [State.updArr, upd]))
    (hb 16 (by omega) _ (by simp [State.updArr, upd])) (by omega)
    (by simp [State.updArr, upd]; omega)) h
  cases store_inv (i := p + 3) (hidx _ 3 (by simp [State.updArr, upd]))
    (hb 24 (by omega) _ (by simp [State.updArr, upd])) (by omega)
    (by simp [State.updArr, upd]; omega) _ h
  refine ⟨_, rfl, p, v, rfl, ?_⟩
  simp only [State.updArr, calleeEntry, write32Mem, byteOf, GlobalState.arr]
  congr 1
  funext a
  by_cases ha : a = "mem" <;> simp [upd, ha]

/-! ### `main`: `write32` through its contract, `read32` by its body -/

theorem bytesMain_holds (hw : ProcHolds write32Spec bytesProg.table "write32") :
    Holds bytesSpec bytesProg := by
  obtain ⟨wproc, hwp, hwsafe⟩ := hw
  have hwlen : wproc.params.length = 2 := by simp [bytesProg] at hwp; subst hwp; rfl
  refine ⟨_, rfl, fun σ₀ hentry hpre o ho => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hml : (contents "mem").length = (gv "size").toNat := by
    simpa [bytesProg, findSize, evalExpr] using hlen "mem"
  simp only [bytesSpec, State.gv] at hpre
  obtain ⟨hp0, hps⟩ := hpre
  generalize hb : gv "buf" = p at *
  have hmem : p + 4 ≤ (contents "mem").length := by omega
  have hcall := hwsafe (⟨gv, contents⟩, [p, 0x12345678]) (by simp [hwlen])
    ⟨_, _, rfl, hp0, by simp [GlobalState.arr]; omega, by decide, by decide⟩
  have hargs : evalArgs [G "buf", BV.lit 32 0x12345678]
      (⟨⟨gv, contents⟩, fun _ => 0⟩ : State) = .ok [p, 0x12345678] := by
    simp [evalArgs, evalExpr, hb]; rfl
  have hw : wproc = write32 := by simp [bytesProg] at hwp; exact hwp.symm
  subst hw
  cases ho with
  | seq_ret h => cases h
  | seq_err h =>
    cases h with
    | call_err_args ha => rw [hargs] at ha; cases ha
    | call_undef _ hp => simp [bytesProg] at hp
    | call_err_body ha hp hbody =>
      rw [hargs] at ha; cases ha; rw [hwp] at hp; cases hp
      obtain ⟨_, he, _⟩ := hcall _ hbody
      cases he
  | seq_ok h₁ h₂ =>
  cases h₁ with
  | call_ok ha hp hbody =>
  rw [hargs] at ha; cases ha; rw [hwp] at hp; cases hp
  obtain ⟨_, he, hpost⟩ := hcall _ hbody
  cases he
  -- the globals `write32` leaves
  rename_i e
  have hglob : e.state.glob =
      { vars := gv, arrs := upd contents "mem" (write32Mem (contents "mem") p 0x12345678) } := by
    rcases e with σ' | ⟨_ | _, σ'⟩
    · obtain ⟨_, _, hargs', h⟩ := hpost
      simp at hargs'; obtain ⟨rfl, rfl⟩ := hargs'; exact h
    · obtain ⟨_, _, hargs', h⟩ := hpost
      simp at hargs'; obtain ⟨rfl, rfl⟩ := hargs'; exact h
    · exact hpost.elim
  -- what `read32` returns on that memory
  have r : ∀ k : Nat, k < 4 → (write32Mem (contents "mem") p 0x12345678)[(p + k).toNat]? =
      some (byteOf 0x12345678 k) := write32Mem_get _ _ _ hp0 hmem
  have r0 : (write32Mem (contents "mem") p 0x12345678)[p.toNat]? =
      some (byteOf 0x12345678 0) := by simpa using r 0 (by decide)
  have r1 : (write32Mem (contents "mem") p 0x12345678)[(p + 1).toNat]? =
      some (byteOf 0x12345678 1) := by simpa using r 1 (by decide)
  have r2 : (write32Mem (contents "mem") p 0x12345678)[(p + 2).toNat]? =
      some (byteOf 0x12345678 2) := by simpa using r 2 (by decide)
  have r3 : (write32Mem (contents "mem") p 0x12345678)[(p + 3).toNat]? =
      some (byteOf 0x12345678 3) := by simpa using r 3 (by decide)
  have h1 : 0 ≤ p + 1 := by omega
  have h2 : 0 ≤ p + 2 := by omega
  have h3 : 0 ≤ p + 3 := by omega
  have hval : ∀ e', BigStep bytesProg.table read32.body
      (calleeEntry e.state.glob read32 [p]) e' →
      e' = .ok (.ret (some 0x12345678) (calleeEntry e.state.glob read32 [p])) := by
    intro e' h
    cases h with
    | retv_err hv =>
      simp [evalExpr, IntBinOp.apply, hglob, upd, r0, r1, r2, r3, hp0, h1, h2, h3, byteOf] at hv
      cases hv
    | retv_ok hv =>
      simp [evalExpr, IntBinOp.apply, hglob, upd, r0, r1, r2, r3, hp0, h1, h2, h3, byteOf] at hv
      cases hv; rfl
  cases h₂ with
  | seq_ret h => cases h
  | seq_err h =>
    cases h with
    | lcall_err_args ha => simp [evalArgs, evalExpr] at ha
    | lcall_undef _ hp => simp [bytesProg] at hp
    | lcall_err_body ha hp hbody =>
      simp [evalArgs, evalExpr, hglob, hb] at ha; subst ha
      simp [bytesProg] at hp; subst hp
      cases hval _ hbody
    | lcall_noval ha hp hbody hnone =>
      simp [evalArgs, evalExpr, hglob, hb] at ha; subst ha
      simp [bytesProg] at hp; subst hp
      cases hval _ hbody; cases hnone
  | seq_ok h₁ h₂ =>
    cases h₁ with
    | lcall_ok ha hp hbody =>
      simp [evalArgs, evalExpr, hglob, hb] at ha; subst ha
      simp [bytesProg] at hp; subst hp
      cases hval _ hbody
      cases h₂ with
      | assert_ok _ => exact ⟨_, rfl, trivial⟩
      | assert_false hf => simp [evalBExpr, evalExpr, upd] at hf; exact absurd hf (by decide)
      | assert_err hf => simp [evalBExpr, evalExpr, upd] at hf

theorem bytesProg_holds : Holds bytesSpec bytesProg :=
  bytesMain_holds write32_holds

end LHL.Opsem.Examples.Bytes
