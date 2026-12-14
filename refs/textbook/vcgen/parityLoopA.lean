open LHL.Vcgen LHL.Bench.Textbook.ParityLoopA

/-- The loop invariant: `e = ⌈i/2⌉`, `o = ⌊i/2⌋`, `0 ≤ i ≤ n`. -/
def parityLoopA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "e" = (σ.loc "i" + 1) / 2 ∧ σ.loc "o" = σ.loc "i" / 2

theorem parityLoopA_vc : MainVC program [] spec [parityLoopA_inv] := by
  vc_gen [program, mainBody, spec, parityLoopA_inv]
  vc_intros
  vc_arith

theorem parityLoopA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.ParityLoopA.spec LHL.Bench.Textbook.ParityLoopA.program :=
  .of_main parityLoopA_vc
