open LHL.Vcgen LHL.Bench.Textbook.BucketizeA

theorem bucketizeA_getD_set (l : List Int) (p j : Nat) (v : Int) (hp : p < l.length) :
    (l.set p v)[j]?.getD 0 = if j = p then v else l[j]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : p = j
  · subst h; simp [hp]
  · simp [h, Ne.symm h]

theorem bucketizeA_countP_take_succ (p : Int → Bool) (l : List Int) (k : Nat) (h : k < l.length) :
    (l.take (k + 1)).countP p = (l.take k).countP p + (if p (l[k]?.getD 0) then 1 else 0) := by
  rw [List.take_add_one, List.countP_append]
  simp [List.getElem?_eq_getElem h, List.countP_cons]

/-- The zeroing loop: globals but `c` unchanged, `|c| = b`, `0 ≤ j ≤ b`, `c[0..j) = 0`. -/
def bucketizeA_inv : Inv := fun σ₀ σ =>
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = σ₀.glob.arrs "a" ∧
  (σ.glob.arrs "c").length = (σ₀.glob.vars "b").toNat ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" ≤ σ₀.glob.vars "b" ∧
  ∀ k : Nat, (k : Int) < σ.loc "j" → (σ.glob.arrs "c")[k]?.getD 0 = 0

/-- The counting loop: as above, `0 ≤ i ≤ n`, and `c[j]` counts the entries of `a[0..i)`
    with residue `j`. -/
def bucketizeA_inv2 : Inv := fun σ₀ σ =>
  let b := σ₀.glob.vars "b"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = σ₀.glob.arrs "a" ∧
  (σ.glob.arrs "c").length = b.toNat ∧
  0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  ∀ j : Nat, j < b.toNat → (σ.glob.arrs "c")[j]?.getD 0 =
    Int.ofNat (((σ₀.glob.arrs "a").take (σ.loc "i").toNat).countP (fun x => x % b == Int.ofNat j))

theorem bucketizeA_vc : MainVC program [] spec [bucketizeA_inv, bucketizeA_inv2] := by
  vc_gen [program, mainBody, spec, LenIs, bucketizeA_inv, bucketizeA_inv2]
  vc_intros
  all_goals clear hentry
  vc_arith
  all_goals generalize hb : σ₀.glob.vars "b" = b at *
  all_goals have hb0 : b ≠ 0 := by omega
  all_goals try
    (have := Int.emod_nonneg ((σ₀.glob.arrs "a")[(σw2.loc "i").toNat]?.getD 0) hb0
     have := Int.emod_lt_of_pos ((σ₀.glob.arrs "a")[(σw2.loc "i").toNat]?.getD 0) (by omega : 0 < b)
     omega)
  case while2.inductive =>
    have hi : (σw2.loc "i").toNat < (σ₀.glob.arrs "a").length := by omega
    generalize hx : (σ₀.glob.arrs "a")[(σw2.loc "i").toNat]?.getD 0 = x
    have := Int.emod_nonneg x hb0
    have := Int.emod_lt_of_pos x (by omega : 0 < b)
    rw [bucketizeA_getD_set _ _ _ _ (by omega),
      show (σw2.loc "i" + 1).toNat = (σw2.loc "i").toNat + 1 by omega,
      bucketizeA_countP_take_succ _ _ _ hi, hx]
    split
    · rename_i hj
      have hj' : x % b = (j : Int) := by omega
      rw [inv2_6 _ (by omega), hj]
      simp [hj']
    · rename_i hj
      have hj' : ¬ x % b = (j : Int) := by omega
      rw [inv2_6 _ h]
      simp [hj']

theorem bucketizeA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.BucketizeA.spec LHL.Bench.Textbook.BucketizeA.program :=
  .of_main bucketizeA_vc
