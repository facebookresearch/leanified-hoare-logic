open LHL.Vcgen LHL.Bench.Textbook.ArraySum

/-- The loop invariant: `a` unchanged, `0 ≤ i ≤ n`, `s` is the sum of `a[0..i)`. -/
def arraySum_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "s" = ((σ₀.glob.arrs "a").take (σ.loc "i").toNat).sum

theorem arraySum_sum_take_succ (l : List Int) (k : Nat) :
    (l.take (k + 1)).sum = (l.take k).sum + l[k]?.getD 0 := by
  rw [List.take_add_one, List.sum_append]
  cases l[k]? <;> simp

theorem arraySum_vc : MainVC program [] spec [arraySum_inv] := by
  vc_gen [program, mainBody, spec, LenIs, arraySum_inv]
  vc_intros
  vc_entry
  vc_arith
  case while1.inductive =>
    rw [inv1_4, show (σw1.loc "i" + 1).toNat = (σw1.loc "i").toNat + 1 by omega, arraySum_sum_take_succ]

theorem arraySum_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.ArraySum.spec LHL.Bench.Textbook.ArraySum.program :=
  .of_main arraySum_vc
