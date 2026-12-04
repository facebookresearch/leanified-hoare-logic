open LHL.Vcgen LHL.Bench.Textbook.CountUpDown

/-- The loop invariant: `x + y = n`, `0 ≤ x`. -/
def countUpDown_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ σ.loc "x" + σ.loc "y" = σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "x"

theorem countUpDown_vc : MainVC program [] spec [countUpDown_inv] := by
  vc_gen [program, mainBody, spec, countUpDown_inv]
  vc_intros
  vc_arith

theorem countUpDown_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.CountUpDown.spec LHL.Bench.Textbook.CountUpDown.program :=
  .of_main countUpDown_vc
