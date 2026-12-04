open LHL.Vcgen LHL.Bench.Textbook.TwoSpeeds

/-- The loop invariant: `y = 3x`, `0 ≤ x ≤ n`. -/
def twoSpeeds_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "x" ∧ σ.loc "x" ≤ σ₀.glob.vars "n" ∧ σ.loc "y" = 3 * σ.loc "x"

theorem twoSpeeds_vc : MainVC program [] spec [twoSpeeds_inv] := by
  vc_gen [program, mainBody, spec, twoSpeeds_inv]
  vc_intros
  vc_arith

theorem twoSpeeds_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.TwoSpeeds.spec LHL.Bench.Textbook.TwoSpeeds.program :=
  .of_main twoSpeeds_vc
