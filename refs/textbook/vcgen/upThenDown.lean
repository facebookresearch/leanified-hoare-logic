open LHL.Vcgen LHL.Bench.Textbook.UpThenDown

/-- First loop: `0 ≤ x ≤ n`. -/
def upThenDown_inv1 : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "x" ∧ σ.loc "x" ≤ σ₀.glob.vars "n"

/-- Second loop: `mid = n`, `0 ≤ x`. -/
def upThenDown_inv2 : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ σ.loc "mid" = σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "x"

theorem upThenDown_vc : MainVC program [] spec [upThenDown_inv1, upThenDown_inv2] := by
  vc_gen [program, mainBody, spec, upThenDown_inv1, upThenDown_inv2]
  vc_intros
  vc_arith

theorem upThenDown_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.UpThenDown.spec LHL.Bench.Textbook.UpThenDown.program :=
  .of_main upThenDown_vc
