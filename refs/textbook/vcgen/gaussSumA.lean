open LHL.Vcgen LHL.Bench.Textbook.GaussSumA

/-- The loop invariant: `2s = i(i - 1)`, `1 ≤ i ≤ n + 1`. -/
def gaussSumA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" + 1 ∧
  2 * σ.loc "s" = σ.loc "i" * (σ.loc "i" - 1)

theorem gaussSumA_vc : MainVC program [] spec [gaussSumA_inv] := by
  vc_gen [program, mainBody, spec, gaussSumA_inv]
  vc_intros
  vc_arith
  case post =>
    have hi : σw1.loc "i" = σ₀.glob.vars "n" + 1 := by omega
    rw [inv1_4, hi, Int.add_sub_cancel, Int.mul_comm]

theorem gaussSumA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.GaussSumA.spec LHL.Bench.Textbook.GaussSumA.program :=
  .of_main gaussSumA_vc
