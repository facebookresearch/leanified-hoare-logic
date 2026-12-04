open LHL.Vcgen LHL.Bench.Textbook.Sum01

/-- The loop invariant: `sn = 2i`, `0 ≤ i ≤ n`. -/
def sum01_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧ σ.loc "sn" = 2 * σ.loc "i"

theorem sum01_vc : MainVC program [] spec [sum01_inv] := by
  vc_gen [program, mainBody, spec, sum01_inv]
  vc_intros
  vc_arith

theorem sum01_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.Sum01.spec LHL.Bench.Textbook.Sum01.program :=
  .of_main sum01_vc
