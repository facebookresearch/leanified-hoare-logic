open LHL.Vcgen LHL.Bench.Textbook.IsqrtA

/-- The loop invariant: `0 ≤ r`, `r² ≤ n`. -/
def isqrtA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "r" ∧ σ.loc "r" * σ.loc "r" ≤ σ₀.glob.vars "n"

theorem isqrtA_vc : MainVC program [] spec [isqrtA_inv] := by
  vc_gen [program, mainBody, spec, isqrtA_inv]
  vc_intros
  vc_arith

theorem isqrtA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.IsqrtA.spec LHL.Bench.Textbook.IsqrtA.program :=
  .of_main isqrtA_vc
