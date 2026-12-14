import LHL.WP.WPHelpers
import LHL.Bench.Textbook.MeanPositiveB

namespace LHL.Task
open LHL

-- !task @start
open LHL.WP in
theorem meanPositiveB_ok : LHL.WP.ProgramProvable LHL.Bench.Textbook.MeanPositiveB.spec LHL.Bench.Textbook.MeanPositiveB.program := by
  refine programProvable_of_noSpecs ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  simp only [LHL.Bench.Textbook.MeanPositiveB.spec, LHL.Bench.Textbook.MeanPositiveB.LenIs,
    State.gv, State.arr] at hpre ⊢
  obtain ⟨⟨hn, hlen⟩, hn1, hex⟩ := hpre
  generalize hxs : σ₀.glob.arrs "a" = xs at hlen hex
  wp_steps
  refine .seq_wp (.whileInv (fun τ => τ.glob = σ₀.glob ∧ 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ σ₀.glob.vars "n" ∧
      τ.loc "cnt" = (((xs.take (τ.loc "i").toNat).filter (0 < ·)).length : Int) ∧
      τ.loc "tot" = ((xs.take (τ.loc "i").toNat).filter (0 < ·)).sum) (by wp_eval [List.take_zero, List.filter_nil, List.length_nil, List.sum_nil]; omega) ?_)
  rintro τ ⟨hg, h1, h2, hc, ht⟩
  refine ⟨_, rfl, fun hb => ?_, fun hb => ?_⟩ <;> wp_eval [hg] at hb
  · have hi : (τ.loc "i").toNat < xs.length := by omega
    have htake : xs.take (τ.loc "i" + 1).toNat = xs.take (τ.loc "i").toNat ++ [xs[(τ.loc "i").toNat]] := by
      rw [show (τ.loc "i" + 1).toNat = (τ.loc "i").toNat + 1 by omega, List.take_add_one]
      simp [hi]
    wp_if hpos
    · wp_steps [hg, hxs, hi, h1]
      wp_eval [hg, hxs, Lib.getD_eq_getElem hi] at hpos ⊢
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> rw [htake, List.filter_append] <;> simp [hc, ht, hpos]
    · wp_steps
      wp_eval [hg, hxs, Lib.getD_eq_getElem hi] at hpos ⊢
      refine ⟨by omega, by omega, ?_, ?_⟩ <;> rw [htake, List.filter_append] <;> simp [hc, ht, hpos]
    · wp_eval [hg, hxs]; omega
  · have htk : xs.take (τ.loc "i").toNat = xs := by
      rw [show (τ.loc "i").toNat = xs.length by omega, List.take_length]
    rw [htk] at hc ht
    have hc1 : 0 < τ.loc "cnt" := by
      obtain ⟨x, hx, hx0⟩ := hex
      have : 0 < (xs.filter (0 < ·)).length := List.length_pos_iff_exists_mem.mpr ⟨x, by simp [hx, hx0]⟩
      omega
    wp_steps [show τ.loc "cnt" ≠ 0 by omega]
    wp_eval [hg, hxs, Int.ofNat_eq_natCast]
    rw [← hc, ← ht]
    exact ⟨Int.ediv_mul_le _ (by omega), Int.lt_ediv_add_one_mul_self _ hc1⟩
-- !task @end

end LHL.Task
