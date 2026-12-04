open LHL.Vcgen LHL.Bench.Textbook.MatElemA

theorem matElemA_vc : MainVC program [] spec [] := by
  vc_gen [program, mainBody, spec]
  vc_intros
  vc_entry
  case in_bounds => exact Int.add_nonneg (Int.mul_nonneg hpre_1 (by omega)) hpre_3
  case in_bounds =>
    have : (σ₀.glob.vars "i" + 1) * σ₀.glob.vars "c" ≤ σ₀.glob.vars "r" * σ₀.glob.vars "c" :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.one_mul] at this
    have := Int.mul_nonneg hpre_1 (show 0 ≤ σ₀.glob.vars "c" by omega)
    omega
  vc_arith

theorem matElemA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.MatElemA.spec LHL.Bench.Textbook.MatElemA.program :=
  .of_main matElemA_vc
