import LHL.WP.WPHelpers
import LHL.Bench.Textbook.ReverseArr

namespace LHL.Task
open LHL

-- !task @start
open LHL.WP in
theorem reverseArr_ok : LHL.WP.ProgramProvable LHL.Bench.Textbook.ReverseArr.spec LHL.Bench.Textbook.ReverseArr.program := by
  refine programProvable_of_noSpecs ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨⟨hn, hlen⟩, ⟨-, hblen⟩⟩ : (0 ≤ σ₀.glob.vars "n" ∧
      (σ₀.glob.arrs "a").length = (σ₀.glob.vars "n").toNat) ∧ (0 ≤ σ₀.glob.vars "n" ∧
      (σ₀.glob.arrs "b").length = (σ₀.glob.vars "n").toNat) := hpre
  generalize hxs : σ₀.glob.arrs "a" = xs at hlen
  refine .lassign_seq rfl ?_
  refine .whileInv (fun τ => τ.glob.vars = σ₀.glob.vars ∧ τ.glob.arrs "a" = xs ∧
      (τ.glob.arrs "b").length = xs.length ∧ 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ σ₀.glob.vars "n" ∧
      ∀ j < (τ.loc "i").toNat, (τ.glob.arrs "b").getD j 0 = xs.getD (xs.length - 1 - j) 0)
    ⟨rfl, hxs, by simp [State.updLocal]; omega, by wp_eval, by wp_eval; omega, fun j hj => by simp [State.updLocal, upd] at hj⟩ ?_
  rintro τ ⟨hv, ha, hbl, h1, h2, hI⟩
  refine ⟨_, rfl, fun hb => ?_, fun hb => ?_⟩ <;> simp [IntCmpOp.apply, hv] at hb
  · have hi : (τ.loc "i").toNat < xs.length := by omega
    have hk : (σ₀.glob.vars "n" - 1 - τ.loc "i").toNat < xs.length := by omega
    wp_steps [ha, hv, hk, hbl, hi]
    wp_eval [ha, hv, hbl] at hI ⊢
    refine ⟨by omega, by omega, fun j hj => ?_⟩
    rcases (by omega : (j : Int) < τ.loc "i" ∨ (τ.loc "i").toNat = j) with hj' | hji
    · rw [ite_eq_right (by omega)]; exact hI j (by omega)
    · have hjn : (σ₀.glob.vars "n" - 1 - τ.loc "i").toNat = xs.length - 1 - j := by omega
      simp [hji, hjn, show j < xs.length by omega, show xs.length - 1 - j < xs.length by omega]
  · simp only [LHL.Bench.Textbook.ReverseArr.spec, State.arr, Exit.state, hxs, ha]
    simp only [List.getD_eq_getElem?_getD] at hI
    refine ⟨Lib.ext_getD (by simp [hbl]) fun j hj => ?_, trivial⟩
    rw [hI j (by omega), Lib.getD_reverse (by omega)]
-- !task @end

end LHL.Task
