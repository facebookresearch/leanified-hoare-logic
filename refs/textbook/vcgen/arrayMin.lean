open LHL.Vcgen LHL.Bench.Textbook.ArrayMin

/-- The loop invariant: `a` unchanged, `1 ≤ i ≤ n`, `m` is below `a[0..i)` and an element of `a`. -/
def arrayMin_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  (∀ k : Nat, (k : Int) < σ.loc "i" → σ.loc "m" ≤ a[k]?.getD 0) ∧ σ.loc "m" ∈ a

theorem arrayMin_vc : MainVC program [] spec [arrayMin_inv] := by
  vc_gen [program, mainBody, spec, LenIs, IsMin, arrayMin_inv]
  vc_intros
  vc_entry
  vc_arith
  case post =>
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have := inv1_4 k (by omega)
    rwa [List.getElem?_eq_getElem hk, Option.getD_some] at this

theorem arrayMin_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.ArrayMin.spec LHL.Bench.Textbook.ArrayMin.program :=
  .of_main arrayMin_vc
