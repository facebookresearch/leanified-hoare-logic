open LHL.Vcgen LHL.Bench.Textbook.Collatz

/-- The loop invariant: `1 ≤ v`, `0 ≤ steps ≤ budget`. -/
def collatz_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "v" ∧ 0 ≤ σ.loc "steps" ∧ σ.loc "steps" ≤ σ₀.glob.vars "budget"

theorem collatz_vc : MainVC program [] spec [collatz_inv] := by
  vc_gen [program, mainBody, spec, collatz_inv]
  vc_intros
  vc_arith

theorem collatz_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.Collatz.spec LHL.Bench.Textbook.Collatz.program :=
  .of_main collatz_vc
