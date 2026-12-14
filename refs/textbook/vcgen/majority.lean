open LHL.Vcgen LHL.Bench.Textbook.Majority

/-- The loop invariant: the pairing bounds of Boyer–Moore over `a[0..i)`. -/
def majority_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "cnt" ∧
  (∀ x : Int, x ≠ σ.loc "cand" →
    2 * ((a.take (σ.loc "i").toNat).count x : Int) ≤ σ.loc "i" - σ.loc "cnt") ∧
  2 * ((a.take (σ.loc "i").toNat).count (σ.loc "cand") : Int) ≤ σ.loc "i" + σ.loc "cnt"

/-- The cut after either conditional: the same bounds, over `a[0..i]`. -/
def majority_cut : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "cnt" ∧
  (∀ x : Int, x ≠ σ.loc "cand" →
    2 * ((a.take ((σ.loc "i").toNat + 1)).count x : Int) ≤ σ.loc "i" + 1 - σ.loc "cnt") ∧
  2 * ((a.take ((σ.loc "i").toNat + 1)).count (σ.loc "cand") : Int) ≤ σ.loc "i" + 1 + σ.loc "cnt"

theorem majority_count_step (a : List Int) (k : Nat) (hk : k < a.length) (x : Int) :
    ((a.take (k + 1)).count x : Int) = (a.take k).count x + if a[k]?.getD 0 = x then 1 else 0 := by
  rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hk]
  simp only [Option.getD_some, Option.toList_some, List.count_singleton]
  split <;> simp_all [beq_iff_eq]

theorem majority_vc : MainVC program [] spec [majority_inv] [some majority_cut, some majority_cut] := by
  vc_gen [program, mainBody, spec, LenIs, majority_inv, majority_cut]
  vc_intros
  vc_entry
  vc_arith
  case if1.cut.then =>
    rw [majority_count_step _ _ (by omega)]
    split
    · exact absurd (by assumption) (Ne.symm h)
    by_cases hx : x = σw1.loc "cand"
    · subst hx; omega
    · have := inv1_5 x hx; omega
  case if1.cut.then =>
    rw [majority_count_step _ _ (by omega)]
    simp only [ite_true]
    by_cases hx : (σ₀.glob.arrs "a")[(σw1.loc "i").toNat]?.getD 0 = σw1.loc "cand"
    · rw [hx]; omega
    · have := inv1_5 _ hx; omega
  case if2.cut.then =>
    rw [majority_count_step _ _ (by omega)]
    split
    · exact absurd (cond2.symm.trans (by assumption)) (Ne.symm h)
    have := inv1_5 x h; omega
  case if2.cut.then =>
    rw [majority_count_step _ _ (by omega)]; simp only [cond2, ite_true]; omega
  case if2.cut.else =>
    rw [majority_count_step _ _ (by omega)]
    have := inv1_5 x h; split <;> omega
  case if2.cut.else =>
    rw [majority_count_step _ _ (by omega)]; simp only [cond2, ite_false]; omega
  all_goals rw [show (σw1.loc "i" + 1).toNat = (σw1.loc "i").toNat + 1 by omega]
  case while1.inductive => exact cut1_5 x h
  case while1.inductive => omega

theorem majority_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.Majority.spec LHL.Bench.Textbook.Majority.program :=
  .of_main majority_vc
