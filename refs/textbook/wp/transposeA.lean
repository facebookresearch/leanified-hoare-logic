import LHL.WP.WPHelpers
import LHL.Bench.Textbook.TransposeA

namespace LHL.Task
open LHL

-- !task @start
theorem transposeA_idx {R i i' j j' : Nat} (hi : i < R) (hi' : i' < R)
    (h : j * R + i = j' * R + i') : j = j' ∧ i = i' := by
  have h1 := congrArg (· % R) h
  have h2 := congrArg (· / R) h
  simp only [Nat.mul_comm _ R, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h1
  have hR : 0 < R := by omega
  simp only [Nat.mul_comm _ R, Nat.mul_add_div hR, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi'] at h2
  omega

theorem transposeA_lt {R C i j : Nat} (hi : i < R) (hj : j < C) : i * C + j < R * C := by
  have : (i + 1) * C ≤ R * C := Nat.mul_le_mul_right C (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem transposeA_toNat (a b c : Nat) : ((a : Int) * b + c).toNat = a * b + c := by
  rw [show ((a : Int) * b + c) = ((a * b + c : Nat) : Int) by push_cast; rfl, Int.toNat_natCast]

theorem transposeA_nonneg (a b c : Nat) : 0 ≤ (a : Int) * b + c := by
  rw [show ((a : Int) * b + c) = ((a * b + c : Nat) : Int) by push_cast; rfl]; omega

open LHL.WP in
theorem transposeA_ok : LHL.WP.ProgramProvable LHL.Bench.Textbook.TransposeA.spec LHL.Bench.Textbook.TransposeA.program := by
  refine programProvable_of_noSpecs ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨hr, hc, -, hla, hlb⟩ : 1 ≤ σ₀.glob.vars "r" ∧ 1 ≤ σ₀.glob.vars "c" ∧
      0 ≤ σ₀.glob.vars "r" * σ₀.glob.vars "c" ∧
      (σ₀.glob.arrs "a").length = (σ₀.glob.vars "r" * σ₀.glob.vars "c").toNat ∧
      (σ₀.glob.arrs "b").length = (σ₀.glob.vars "r" * σ₀.glob.vars "c").toNat := hpre
  obtain ⟨R, hR⟩ : ∃ R : Nat, σ₀.glob.vars "r" = R := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨C, hC⟩ : ∃ C : Nat, σ₀.glob.vars "c" = C := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [hR, hC, ← Int.natCast_mul, Int.toNat_natCast] at hla hlb
  generalize hA : σ₀.glob.arrs "a" = A at hla
  refine .lassign_seq rfl ?_
  refine .whileInv (fun τ => τ.glob.vars = σ₀.glob.vars ∧ τ.glob.arrs "a" = A ∧
      (τ.glob.arrs "b").length = R * C ∧ ∃ i : Nat, τ.loc "i" = i ∧ i ≤ R ∧
      ∀ i' < i, ∀ j' < C, (τ.glob.arrs "b").getD (j' * R + i') 0 = A.getD (i' * C + j') 0)
    ⟨rfl, hA, hlb, 0, rfl, by omega, fun _ h => by omega⟩ ?_
  rintro τ ⟨hv, ha, hlb', i, hi, hiR, hdone⟩
  refine ⟨_, rfl, fun hb => ?_, fun hb => ?_⟩ <;> simp [IntCmpOp.apply, hv, hi, hR] at hb
  · refine .seq_assoc (.lassign_seq rfl (.seq_wp (.whileInv (fun υ =>
        υ.glob.vars = σ₀.glob.vars ∧ υ.glob.arrs "a" = A ∧ (υ.glob.arrs "b").length = R * C ∧
        υ.loc "i" = i ∧ ∃ j : Nat, υ.loc "j" = j ∧ j ≤ C ∧
        (∀ i' < i, ∀ j' < C, (υ.glob.arrs "b").getD (j' * R + i') 0 = A.getD (i' * C + j') 0) ∧
        ∀ j' < j, (υ.glob.arrs "b").getD (j' * R + i) 0 = A.getD (i * C + j') 0)
      ⟨hv, ha, hlb', by simp [State.updLocal, upd, hi], 0, rfl, by omega, hdone,
        fun _ h => by omega⟩ ?_)))
    rintro υ ⟨hv', ha', hlb'', hi', j, hj, hjC, hdone', hrow⟩
    refine ⟨_, rfl, fun hb' => ?_, fun hb' => ?_⟩ <;> simp [IntCmpOp.apply, hv', hj, hC] at hb'
    · have hsrc : i * C + j < A.length := by rw [hla]; exact transposeA_lt hb hb'
      have hdst : j * R + i < (υ.glob.arrs "b").length := by
        rw [hlb'', Nat.mul_comm R C]; exact transposeA_lt hb' hb
      wp_steps [hj, hi', hv', hR, hC, ha', transposeA_toNat, transposeA_nonneg, hsrc, hdst]
      wp_eval [hv', ha', hlb'', hi', hj, hR, transposeA_toNat] at hrow hdone' ⊢
      refine ⟨j + 1, by omega, by omega, fun i' hi'' j' hj' => ?_, fun j' hj' => ?_⟩
      · have hne : j * R + i ≠ j' * R + i' := fun h => by
          have := (transposeA_idx hb (by omega) h).2; omega
        rw [ite_eq_right fun h => hne h.1]; exact hdone' i' hi'' j' hj'
      · rcases (by omega : j' < j ∨ j' = j) with h | rfl
        · have hne : j * R + i ≠ j' * R + i := by
            intro h'; have := (transposeA_idx hb hb h').1; omega
          rw [ite_eq_right fun h => hne h.1]; exact hrow j' h
        · rw [ite_eq_left ⟨rfl, hlb'' ▸ hdst⟩]
    · refine .lassign rfl ?_
      simp only [onOk_ok, State.updLocal, upd]
      refine ⟨hv', ha', hlb'', i + 1, by simp [hi'], by omega, fun i' hi'' j' hj' => ?_⟩
      rcases (by omega : i' < i ∨ i' = i) with h | rfl
      · exact hdone' i' h j' hj'
      · exact hrow j' (by omega)
  · simp only [LHL.Bench.Textbook.TransposeA.spec, State.arr, State.gv, Exit.state, hR, hC,
      Int.toNat_natCast, ha, hA]
    refine ⟨hlb', fun i' hi'' j' hj' => hdone i' (by omega) j' hj', trivial⟩
-- !task @end

end LHL.Task
