open LHL.Vcgen LHL.Bench.Textbook.DivModB

/-- The loop invariant: `q·y + r = x`, `0 ≤ r`. -/
def divModB_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ σ.loc "q" * σ₀.glob.vars "y" + σ.loc "r" = σ₀.glob.vars "x" ∧ 0 ≤ σ.loc "r"

theorem divModB_vc : MainVC program [] spec [divModB_inv] := by
  vc_gen [program, mainBody, spec, divModB_inv]
  vc_intros
  vc_arith

theorem divModB_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.DivModB.spec LHL.Bench.Textbook.DivModB.program :=
  .of_main divModB_vc
