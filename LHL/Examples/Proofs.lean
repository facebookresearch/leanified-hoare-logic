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
  Proofs and disproofs about the example programs, done directly on the
  big-step semantics (through the inversion rules of
  `LHL/Examples/SafeRules.lean`), to show that `Holds` and `ProcHolds`
  are usable as stated.
-/

import LHL.Examples.Programs
import LHL.Examples.SafeRules

namespace LHL.Examples

/-- Unfold evaluation and state updates on concrete syntax. -/
syntax "eval_simp" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| eval_simp) => `(tactic|
      simp [evalBExpr, evalExpr, evalArgs, State.updLocal, State.updGVar, State.updArr,
        upd, IntCmpOp.apply, IntBinOp.apply, IntUnOp.apply, calleeEntry, assignParams])
  | `(tactic| eval_simp [$xs,*]) => do
      let extra ← xs.getElems.mapM fun x => `(Lean.Parser.Tactic.simpLemma| $x:ident)
      `(tactic|
        simp [evalBExpr, evalExpr, evalArgs, State.updLocal, State.updGVar, State.updArr,
          upd, IntCmpOp.apply, IntBinOp.apply, IntUnOp.apply, calleeEntry, assignParams,
          $extra,*])

attribute [local simp] clampProc factProc write32 read32 incr searchFind

/-! ## `assume false` -/

theorem vacuous_holds (s : Spec) : Holds s vacuousProg := by
  refine ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  exact safe_seq (safe_assume (bv := false) rfl (fun h => nomatch h))

/-! ## SV-COMP style -/

theorem svSafe_holds : Holds safetySpec svSafe := by
  refine ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  refine safe_seq (safe_havocL fun x => safe_seq ?_)
  refine safe_assume (bv := decide (0 ≤ x) && decide (x < 100))
    (by eval_simp; cases decide (0 ≤ x) <;> rfl) (fun hb => ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  refine safe_seq (safe_lassign rfl ?_)
  exact safe_assert (by eval_simp; omega) trivial

/-- A run from any entry state with `x = 50` fails the assertion. -/
theorem svBug_not_holds : ¬ Holds safetySpec svBug := by
  rintro ⟨proc, hp, H⟩
  cases hp
  let σ₀ : State := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩
  have hentry : IsEntryState svBug σ₀ := ⟨_, _, rfl, fun _ => rfl⟩
  have hrun : BigStep svBug.table (svBody 100) σ₀ (.error .assertionFailed) :=
    .seq_ok (.havocL 50) (.seq_ok (.assume_ok (by eval_simp))
      (.seq_ok (.lassign_ok rfl) (.assert_false (by eval_simp))))
  obtain ⟨_, he, _⟩ := H σ₀ hentry trivial _ hrun
  cases he

/-! ## Faults -/

theorem divProg_not_holds : ¬ Holds safetySpec divProg := by
  rintro ⟨proc, hp, H⟩
  cases hp
  let σ₀ : State := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩
  have hentry : IsEntryState divProg σ₀ := ⟨_, _, rfl, fun _ => rfl⟩
  obtain ⟨_, he, _⟩ := H σ₀ hentry trivial _ (.lassign_err (k := .divisionByZero) rfl)
  cases he

theorem noValProg_not_holds : ¬ Holds safetySpec noValProg := by
  rintro ⟨proc, hp, H⟩
  cases hp
  let σ₀ : State := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩
  have hentry : IsEntryState noValProg σ₀ := ⟨_, _, rfl, fun _ => rfl⟩
  have hrun : BigStep noValProg.table (.lcall "x" "f" []) σ₀ (.error .noReturnValue) :=
    .lcall_noval rfl rfl .skip rfl
  obtain ⟨_, he, _⟩ := H σ₀ hentry trivial _ hrun
  cases he

/-! ## Globals and void calls -/

theorem counter_holds : Holds counterSpec counterProg := by
  refine ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  refine safe_seq (safe_havocG fun h => safe_seq (safe_gassign rfl (safe_seq ?_)))
  refine safe_call rfl rfl (safe_gassign rfl ?_)
  refine safe_seq (safe_call rfl rfl (safe_gassign rfl ?_))
  refine safe_retv rfl ?_
  simp [counterSpec, Exit.retVal, Exit.state, State.gv, State.updGVar, calleeEntry, upd]

/-! ## A library function: its contract, and a caller using only the contract -/

theorem clamp_holds : ProcHolds clampSpec clampProg.table "clamp" := by
  refine ⟨clampProc, rfl, ?_⟩
  rintro ⟨γ, vs⟩ - ⟨x, lo, hi, rfl, hle⟩
  by_cases h1 : x < lo
  · refine safe_ite (bv := true) (by eval_simp; omega) (safe_retv rfl ?_)
    simp [clampSpec, Contract.returning, calleeEntry, assignParams, upd]
    exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, by omega⟩
  · refine safe_ite (bv := false) (by eval_simp; omega) ?_
    by_cases h2 : x > hi
    · refine safe_ite (bv := true) (by eval_simp; omega) (safe_retv rfl ?_)
      simp [clampSpec, Contract.returning, calleeEntry, assignParams, upd]
      exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, by omega⟩
    · refine safe_ite (bv := false) (by eval_simp; omega) (safe_retv rfl ?_)
      simp [clampSpec, Contract.returning, calleeEntry, assignParams, upd]
      exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, by omega⟩

/-- `main` is proved from `clamp`'s contract, without looking at its body. -/
theorem clampMain_holds (hclamp : ProcHolds clampSpec clampProg.table "clamp") :
    Holds clampMainSpec clampProg := by
  refine ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  refine safe_seq (safe_lcall_spec hclamp rfl (fun proc hp => ?_) ?_ ?_)
  · simp [clampProg, Program.table, tableOf, findProc] at hp
    subst hp; rfl
  · exact ⟨_, _, _, rfl, by omega⟩
  · rintro (_ | ⟨_ | v, σ'⟩) hpost
    · exact hpost.elim
    · exact hpost.elim
    obtain ⟨x, lo, hi, hargs, hlo, hhi, -, -⟩ := hpost
    simp only [List.cons.injEq] at hargs
    obtain ⟨-, rfl, rfl, -⟩ := hargs
    refine ⟨v, rfl, safe_gassign rfl ?_⟩
    simp [clampMainSpec, Exit.state, State.gv, State.updGVar, upd]
    omega

theorem clampProg_holds : Holds clampMainSpec clampProg :=
  clampMain_holds clamp_holds

/-! ## Recursion -/

theorem fact_holds : ProcHolds factSpec factProg.table "fact" := by
  refine ⟨factProc, rfl, ?_⟩
  rintro ⟨γ, vs⟩ - ⟨n, rfl, hn⟩
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by omega⟩
  clear hn
  induction m with
  | zero =>
      refine safe_ite (bv := true) (by eval_simp) (safe_retv rfl ?_)
      simp [factSpec, Contract.returning, factorial, calleeEntry]
  | succ m ih =>
      refine safe_ite (bv := false) (by eval_simp) (safe_seq ?_)
      refine safe_lcall (vs := [(m : Int)]) (by eval_simp) rfl (safe_conseq ih ?_)
      rintro (_ | ⟨_ | v, σ'⟩) hpost
      · exact hpost.elim
      · exact hpost.elim
      obtain ⟨n', hargs, hv, hglob⟩ := hpost
      simp only [List.cons.injEq, and_true] at hargs
      subst hargs hv
      refine ⟨_, rfl, safe_retv rfl ?_⟩
      simp [factSpec, Contract.returning, Exit.state, calleeEntry, assignParams, upd,
        factorial, hglob]

theorem factMain_holds : Holds factMainSpec factProg := by
  refine ⟨_, rfl, fun σ₀ _ hpre => ?_⟩
  refine safe_seq (safe_lcall_spec fact_holds rfl (fun proc hp => ?_) ?_ ?_)
  · simp [factProg, Program.table, tableOf, findProc] at hp
    subst hp; rfl
  · exact ⟨_, rfl, hpre⟩
  · rintro (_ | ⟨_ | v, σ'⟩) hpost
    · exact hpost.elim
    · exact hpost.elim
    obtain ⟨n, hargs, hv, -⟩ := hpost
    simp only [List.cons.injEq, and_true] at hargs
    subst hargs hv
    refine ⟨_, rfl, safe_gassign rfl ?_⟩
    simp [factMainSpec, Exit.state, State.gv, State.updGVar, upd]

/-! ## Bit-vector code over a byte array -/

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

/-- The values `write32` stores: byte `0` of `v`, and the bytes it
    shifts down. -/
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

theorem write32_holds : ProcHolds write32Spec bytesProg.table "write32" := by
  refine ⟨write32, rfl, ?_⟩
  rintro ⟨γ, vs⟩ - ⟨p, v, rfl, hp0, hplen, hv0, hv1⟩
  simp only [GlobalState.arr] at hplen
  have hb : ∀ s : Nat, s < 32 → ∀ σ : State, σ.loc "v" = v →
      evalExpr (BV.cast 8 (BV.lshr 32 (V "v") (.lit s))) σ = .ok ((v / 2 ^ s) % 256) := by
    intro s hs σ hσ
    rw [eval_byte σ s hs (by omega) (by omega), hσ]
  refine safe_seq (safe_store (i := p) rfl (eval_byte0 _) hp0 (by simpa [calleeEntry] using
    (by omega : p.toNat < (γ.arrs "mem").length)) ?_)
  refine safe_seq (safe_store (i := p + 1) rfl (hb 8 (by omega) _ rfl) (by omega)
    (by simp [State.updArr, upd, calleeEntry]; omega) ?_)
  refine safe_seq (safe_store (i := p + 2) rfl (hb 16 (by omega) _ rfl) (by omega)
    (by simp [State.updArr, upd, calleeEntry]; omega) ?_)
  refine safe_store (i := p + 3) rfl (hb 24 (by omega) _ rfl) (by omega)
    (by simp [State.updArr, upd, calleeEntry]; omega) ?_
  refine ⟨p, v, rfl, ?_⟩
  simp only [State.updArr, calleeEntry, write32Mem, byteOf, GlobalState.arr]
  congr 1
  funext a
  by_cases ha : a = "mem" <;> simp [upd, ha, assignParams]

/-! ## A textbook loop: the maximum of an array -/

/-- The loop invariant of `arrayMax`: globals unchanged, `1 ≤ i ≤ n`,
    `m` bounds `a[0..i)` and is one of its elements. -/
def MaxInv (γ₀ : GlobalState) (a : List Int) (n : Int) (σ : State) : Prop :=
  σ.glob = γ₀ ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  (∀ k (hk : k < a.length), (k : Int) < σ.loc "i" → a[k] ≤ σ.loc "m") ∧
  ∃ k, ∃ hk : k < a.length, a[k] = σ.loc "m"

theorem arrayMax_holds : Holds arrayMaxSpec arrayMax := by
  refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hla : (contents "a").length = (gv "n").toNat := by
    simpa [arrayMax, findSize, evalExpr] using hlen "a"
  simp only [arrayMaxSpec, State.gv] at hpre
  generalize ha : contents "a" = a at hla
  generalize hn : gv "n" = n at hla hpre
  have ha0 : 0 < a.length := by omega
  refine safe_seq (safe_lassign (v := a[0]) (by simp [evalExpr, ha, ha0]) ?_)
  refine safe_seq (safe_lassign rfl ?_)
  refine safe_while (MaxInv ⟨gv, contents⟩ a n) ?_ ?_
  · refine ⟨rfl, by eval_simp, by eval_simp; omega, ?_, ⟨0, ha0, by eval_simp⟩⟩
    intro k hk hki
    have : k = 0 := by simp [State.updLocal, upd] at hki; omega
    subst this
    simp [State.updLocal, upd]
  intro σ ⟨hg, hi1, hin, hle, hex⟩
  have hgn : σ.glob.vars "n" = n := by rw [hg]; exact hn
  have hga : σ.glob.arrs "a" = a := by rw [hg]; exact ha
  refine ⟨decide (σ.loc "i" < n), by simp [evalBExpr, evalExpr, IntCmpOp.apply, hgn], fun hlt => ?_, fun hge => ?_⟩
  · -- one iteration
    simp only [decide_eq_true_eq] at hlt
    have hiN : (σ.loc "i").toNat < a.length := by omega
    have hread : evalExpr (A "a" (V "i")) σ = .ok a[(σ.loc "i").toNat] := by
      simp [evalExpr, hga, hiN]; omega
    refine safe_seq (safe_ite (bv := decide (a[(σ.loc "i").toNat] > σ.loc "m"))
      (by simp only [evalBExpr, hread]; simp [evalExpr, IntCmpOp.apply]) ?_)
    by_cases hgt : a[(σ.loc "i").toNat] > σ.loc "m"
    · simp only [hgt, decide_true, ite_true]
      refine safe_lassign hread (safe_lassign rfl ?_)
      refine ⟨hg, by eval_simp; omega, by eval_simp; omega, ?_, ⟨_, hiN, by eval_simp⟩⟩
      intro k hk hki
      simp [State.updLocal, upd] at hki ⊢
      by_cases hki' : (k : Int) < σ.loc "i"
      · exact Int.le_of_lt (Int.lt_of_le_of_lt (hle k hk hki') hgt)
      · have : k = (σ.loc "i").toNat := by omega
        subst this; exact Int.le_refl _
    · simp only [hgt, decide_false, Bool.false_eq_true, ite_false]
      refine safe_skip (safe_lassign rfl ?_)
      obtain ⟨k₀, hk₀, hk₀m⟩ := hex
      refine ⟨hg, by eval_simp; omega, by eval_simp; omega, ?_, ⟨k₀, hk₀, by simp [State.updLocal, upd, hk₀m]⟩⟩
      intro k hk hki
      simp [State.updLocal, upd] at hki ⊢
      by_cases hki' : (k : Int) < σ.loc "i"
      · exact hle k hk hki'
      · have : k = (σ.loc "i").toNat := by omega
        subst this; omega
  · -- the loop exits: `i = n`
    simp only [decide_eq_false_iff_not, Int.not_lt] at hge
    obtain ⟨k₀, hk₀, hk₀m⟩ := hex
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (by simpa [State.arr, ha] using hv)
      exact hle k hk (by omega)
    · simp only [Exit.state, State.lv, State.arr, ha]
      rw [← hk₀m]; exact List.getElem_mem hk₀
    · simp [Exit.state, State.arr, hg]

/-- The buggy twin fails on `n = 1`, `a = [-1]`: it answers `0`, not an
    element of `a`. -/
def maxBadEntry : State :=
  ⟨⟨fun _ => 1, upd (fun _ => []) "a" [-1]⟩, fun _ => 0⟩

theorem arrayMaxBuggy_not_holds : ¬ Holds arrayMaxSpec arrayMaxBuggy := by
  rintro ⟨proc, hp, H⟩
  cases hp
  have hentry : IsEntryState arrayMaxBuggy maxBadEntry := by
    refine ⟨_, _, rfl, fun ga => ?_⟩
    by_cases h : ga = "a"
    · subst h; rfl
    · simp [arrayMaxBuggy, arrayMax, findSize, upd, h, Ne.symm h]
  have hrun := H maxBadEntry hentry (by simp [arrayMaxSpec, maxBadEntry]) _
    (.seq_ok (.lassign_ok rfl) (.seq_ok (.lassign_ok rfl)
      (.while_true_ok (by eval_simp [maxBadEntry])
        (.seq_ok (.ite_false (by eval_simp [maxBadEntry]) .skip) (.lassign_ok rfl))
        (.while_false (by eval_simp [maxBadEntry])))))
  obtain ⟨_, he, -, hmem, -⟩ := hrun
  cases he
  simp [Exit.state, State.lv, State.arr, State.updLocal, upd, maxBadEntry] at hmem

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

/-- `main` of `bytesProg`, from `write32`'s contract and `read32`'s body:
    the assertion holds. -/
theorem bytesMain_holds (hw : ProcHolds write32Spec bytesProg.table "write32") :
    Holds bytesSpec bytesProg := by
  refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, hlen⟩ := hentry
  have hml : (contents "mem").length = (gv "size").toNat := by
    simpa [bytesProg, findSize, evalExpr] using hlen "mem"
  simp only [bytesSpec, State.gv] at hpre
  obtain ⟨hp0, hps⟩ := hpre
  refine safe_seq (safe_call_spec (vs := [gv "buf", 0x12345678]) hw rfl ?_ ?_ ?_)
  · intro proc hp
    simp [bytesProg, Program.table, tableOf, findProc] at hp
    subst hp; rfl
  · exact ⟨_, _, rfl, hp0, by simp [GlobalState.arr]; omega, by decide, by decide⟩
  intro e hpost
  have hg : ∃ p v, [gv "buf", 0x12345678] = [p, v] ∧ e.state.glob =
      { vars := gv, arrs := upd contents "mem" (write32Mem (contents "mem") p v) } := by
    rcases e with σ' | ⟨_ | _, σ'⟩
    · exact hpost
    · exact hpost
    · exact hpost.elim
  obtain ⟨p, v, hargs, hglob⟩ := hg
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨hpe, hve⟩ := hargs
  subst hpe hve
  generalize hb : gv "buf" = p at *
  have hmem : p + 4 ≤ (contents "mem").length := by omega
  have r : ∀ k : Nat, k < 4 → (write32Mem (contents "mem") p 0x12345678)[(p + k).toNat]? =
      some (byteOf 0x12345678 k) := write32Mem_get _ _ _ hp0 hmem
  have r0 : (write32Mem (contents "mem") p 0x12345678)[p.toNat]? = some (byteOf 0x12345678 0) := by
    simpa using r 0 (by decide)
  have r1 : (write32Mem (contents "mem") p 0x12345678)[(p + 1).toNat]? =
      some (byteOf 0x12345678 1) := by simpa using r 1 (by decide)
  have r2 : (write32Mem (contents "mem") p 0x12345678)[(p + 2).toNat]? =
      some (byteOf 0x12345678 2) := by simpa using r 2 (by decide)
  have r3 : (write32Mem (contents "mem") p 0x12345678)[(p + 3).toNat]? =
      some (byteOf 0x12345678 3) := by simpa using r 3 (by decide)
  refine safe_seq (safe_lcall (vs := [p]) (by simp [evalArgs, evalExpr, hglob, hb]) rfl ?_)
  refine safe_retv (v := 0x12345678) ?_ ⟨_, rfl, ?_⟩
  · have h1 : 0 ≤ p + 1 := by omega
    have h2 : 0 ≤ p + 2 := by omega
    have h3 : 0 ≤ p + 3 := by omega
    simp [evalExpr, IntBinOp.apply, calleeEntry, assignParams, hglob, upd, r0, r1, r2, r3,
      hp0, h1, h2, h3, byteOf]
    rfl
  · exact safe_assert (by simp [evalBExpr, evalExpr, upd]; rfl) trivial

theorem bytesProg_holds : Holds bytesSpec bytesProg :=
  bytesMain_holds write32_holds

end LHL.Examples
