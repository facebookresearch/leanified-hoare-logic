open LHL.Vcgen LHL.Bench.Textbook.ArrayMaxB

/-- The loop invariant: `a` unchanged, `1 ≤ i ≤ n`, `m` bounds `a[0..i)` and is an element of `a`. -/
def arrayMaxB_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  (∀ k : Nat, (k : Int) < σ.loc "i" → a[k]?.getD 0 ≤ σ.loc "m") ∧ σ.loc "m" ∈ a

theorem arrayMaxB_vc : MainVC program [] spec [arrayMaxB_inv] := by
  vc_gen [program, mainBody, spec, LenIs, IsMax, arrayMaxB_inv]
  vc_intros
  vc_entry
  vc_arith
  case post =>
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have := inv1_4 k (by omega)
    rwa [List.getElem?_eq_getElem hk, Option.getD_some] at this

theorem arrayMaxB_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.ArrayMaxB.spec LHL.Bench.Textbook.ArrayMaxB.program :=
  .of_main arrayMaxB_vc
