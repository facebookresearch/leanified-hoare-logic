import LHL.WP.WPHelpers
import LHL.Bench.Textbook.IsPrime

namespace LHL.Task
open LHL

-- !task @start
open LHL.WP in
theorem isPrime_ok : LHL.WP.ProgramProvable LHL.Bench.Textbook.IsPrime.spec LHL.Bench.Textbook.IsPrime.program := by
  refine programProvable_of_noSpecs ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  simp only [LHL.Bench.Textbook.IsPrime.spec, LHL.Bench.Textbook.IsPrime.Prime, State.gv,
    State.lv] at hpre ⊢
  wp_steps
  refine .whileInv (fun τ => τ.glob = σ₀.glob ∧ 2 ≤ τ.loc "d" ∧ (τ.loc "p" = 1 ∨ τ.loc "p" = 0) ∧
      (τ.loc "p" = 1 → ∀ k, 1 < k → k < τ.loc "d" → ¬ k ∣ σ₀.glob.vars "n") ∧
      (τ.loc "p" = 0 → 2 ≤ τ.loc "w" ∧ τ.loc "w" < σ₀.glob.vars "n" ∧ τ.loc "w" ∣ σ₀.glob.vars "n"))
    (by wp_eval; omega) ?_
  rintro τ ⟨hg, hd2, hp01, hp1, hp0⟩
  refine ⟨_, rfl, fun hb => ?_, fun hb => ?_⟩ <;> wp_eval [hg] at hb
  · wp_if hc
    · wp_steps
      wp_eval [hg] at hc ⊢
      have : 2 * τ.loc "d" ≤ τ.loc "d" * τ.loc "d" := Int.mul_le_mul_of_nonneg_right hd2 (by omega)
      exact ⟨by omega, by omega, by omega, Int.dvd_of_emod_eq_zero hc.1.2⟩
    · wp_steps
      wp_eval [hg] at hc ⊢
      refine ⟨by omega, hp01, fun hp k hk1 hk2 hdvd => ?_, hp0⟩
      rcases (by omega : k < τ.loc "d" ∨ k = τ.loc "d") with hk | rfl
      · exact hp1 hp k hk1 hk hdvd
      · exact hc.elim (fun h => h.2 (Int.emod_eq_zero_of_dvd hdvd)) (fun h => h.2 hp)
    · omega
  · wp_eval [hg]
    refine ⟨⟨fun hp => ⟨hpre, fun k hk1 hkn hdvd => ?_⟩, fun ⟨_, hpr⟩ => ?_⟩, fun hp => hp0 hp⟩
    · obtain ⟨m, hm⟩ := hdvd
      have hk0 : 0 < k := by omega
      have hm1 : 1 < m := by
        rcases (by omega : m ≤ 1 ∨ 1 < m) with h | h
        · have : k * m ≤ k * 1 := Int.mul_le_mul_of_nonneg_left h (by omega)
          omega
        · exact h
      have hmn : m ∣ σ₀.glob.vars "n" := ⟨k, by rw [hm, Int.mul_comm]⟩
      rcases (by omega : k < τ.loc "d" ∨ τ.loc "d" ≤ k) with h | h
      · exact hp1 hp k hk1 h ⟨m, hm⟩
      rcases (by omega : m < τ.loc "d" ∨ τ.loc "d" ≤ m) with h' | h'
      · have hmk : m < σ₀.glob.vars "n" := by
          have : 1 * m < k * m := Int.mul_lt_mul_of_pos_right hk1 (by omega)
          omega
        exact hp1 hp m hm1 h' hmn
      · have : τ.loc "d" * τ.loc "d" ≤ k * m := Int.mul_le_mul h h' (by omega) (by omega)
        omega
    · rcases hp01 with h | h
      · exact h
      · obtain ⟨hw2, hwn, hwd⟩ := hp0 h
        exact absurd hwd (hpr _ (by omega) hwn)
-- !task @end

end LHL.Task
