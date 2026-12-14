open LHL.Vcgen LHL.Bench.Textbook.NestedCountA

/-- Outer loop: `c = i·m`, `0 ≤ i ≤ n`. -/
def nestedCountA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "c" = σ.loc "i" * σ₀.glob.vars "m"

/-- Inner loop: `c = i·m + j`, `0 ≤ j ≤ m`. -/
def nestedCountA_inv2 : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < σ₀.glob.vars "n" ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" ≤ σ₀.glob.vars "m" ∧
  σ.loc "c" = σ.loc "i" * σ₀.glob.vars "m" + σ.loc "j"

theorem nestedCountA_vc : MainVC program [] spec [nestedCountA_inv, nestedCountA_inv2] := by
  vc_gen [program, mainBody, spec, nestedCountA_inv, nestedCountA_inv2]
  vc_intros
  vc_arith

theorem nestedCountA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.NestedCountA.spec LHL.Bench.Textbook.NestedCountA.program :=
  .of_main nestedCountA_vc
