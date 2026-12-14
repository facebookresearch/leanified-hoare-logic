open LHL.Vcgen LHL.Bench.Textbook.AverageA

/-- The loop invariant: `a` unchanged, `0 ≤ i ≤ n`, `s` is the sum of `a[0..i)`. -/
def averageA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "s" = ((σ₀.glob.arrs "a").take (σ.loc "i").toNat).sum

theorem averageA_sum_take_succ (l : List Int) (k : Nat) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k]?.getD 0 := by
  rw [List.take_add_one, List.sum_append]
  cases l[k]? <;> simp

theorem averageA_vc : MainVC program [] spec [averageA_inv] := by
  vc_gen [program, mainBody, spec, LenIs, averageA_inv]
  vc_intros
  vc_entry
  vc_arith
  case while1.inductive =>
    rw [inv1_4, show (σw1.loc "i" + 1).toNat = (σw1.loc "i").toNat + 1 by omega, averageA_sum_take_succ]
  case post =>
    have hs : σw1.loc "s" = (σ₀.glob.arrs "a").sum := by
      rw [inv1_4, show (σw1.loc "i").toNat = (σ₀.glob.arrs "a").length by omega, List.take_length]
    rw [← hs]; exact Int.ediv_mul_add_emod _ _
  case post => exact Int.emod_nonneg _ (by omega)
  case post => exact Int.emod_lt_of_pos _ (by omega)

theorem averageA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.AverageA.spec LHL.Bench.Textbook.AverageA.program :=
  .of_main averageA_vc
