open LHL.Vcgen LHL.Bench.Textbook.OddSquares

/-- The loop invariant: `s = i²`, `0 ≤ i ≤ n`. -/
def oddSquares_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "s" = σ.loc "i" * σ.loc "i"

theorem oddSquares_vc : MainVC program [] spec [oddSquares_inv] := by
  vc_gen [program, mainBody, spec, oddSquares_inv]
  vc_intros
  vc_arith

theorem oddSquares_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.OddSquares.spec LHL.Bench.Textbook.OddSquares.program :=
  .of_main oddSquares_vc
