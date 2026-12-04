open LHL.Vcgen LHL.Bench.Textbook.MulByAdd

/-- The loop invariant: `acc = i·b`, `0 ≤ i ≤ a`. -/
def mulByAdd_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "a" ∧
  σ.loc "acc" = σ.loc "i" * σ₀.glob.vars "b"

theorem mulByAdd_vc : MainVC program [] spec [mulByAdd_inv] := by
  vc_gen [program, mainBody, spec, mulByAdd_inv]
  vc_intros
  vc_arith

theorem mulByAdd_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.MulByAdd.spec LHL.Bench.Textbook.MulByAdd.program :=
  .of_main mulByAdd_vc
