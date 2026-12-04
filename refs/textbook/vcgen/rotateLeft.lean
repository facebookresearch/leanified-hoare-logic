open LHL.Vcgen LHL.Bench.Textbook.RotateLeft

theorem rotateLeft_getD_set (l : List Int) (p j : Nat) (v : Int) (hp : p < l.length) :
    (l.set p v)[j]?.getD 0 = if j = p then v else l[j]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : p = j
  · subst h; simp [hp]
  · simp [h, Ne.symm h]

/-- Rotation, cell by cell. -/
theorem rotateLeft_rot (xs : List Int) (k j : Nat) (hk : k < xs.length) (hj : j < xs.length) :
    (xs.drop k ++ xs.take k)[j]?.getD 0 = xs[(j + k) % xs.length]?.getD 0 := by
  by_cases h : j < xs.length - k
  · rw [List.getElem?_append_left (by rw [List.length_drop]; exact h), List.getElem?_drop,
      Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · rw [List.getElem?_append_right (by rw [List.length_drop]; omega), List.getElem?_take,
      List.length_drop]
    have e : (j + k) % xs.length = j - (xs.length - k) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [e]; simp only [show j - (xs.length - k) < k from by omega, ite_true]

/-- The loop invariant: `a` and the integers unchanged, `|b| = n`, `kk = k mod n`,
    `0 ≤ i ≤ n`, and `b[j] = a[(j + kk) mod n]` below `i`. -/
def rotateLeft_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  let n := σ₀.glob.vars "n"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧ (σ.glob.arrs "b").length = n.toNat ∧
  σ.loc "kk" = σ₀.glob.vars "k" % n ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  ∀ j : Nat, (j : Int) < σ.loc "i" →
    (σ.glob.arrs "b")[j]?.getD 0 = a[((j + σ.loc "kk") % n).toNat]?.getD 0

theorem rotateLeft_vc : MainVC program [] spec [rotateLeft_inv] := by
  vc_gen [program, mainBody, spec, LenIs, rotateLeft_inv]
  vc_intros
  vc_entry
  all_goals have hn0 : σ₀.glob.vars "n" ≠ 0 := by omega
  vc_arith
  case in_bounds => exact Int.emod_nonneg _ hn0
  case in_bounds =>
    have := Int.emod_nonneg (σw1.loc "i" + σ₀.glob.vars "k" % σ₀.glob.vars "n") hn0
    have := Int.emod_lt_of_pos (σw1.loc "i" + σ₀.glob.vars "k" % σ₀.glob.vars "n")
      (by omega : 0 < σ₀.glob.vars "n")
    omega
  case while1.inductive =>
    rw [rotateLeft_getD_set _ _ _ _ (by omega)]
    split
    · rename_i hj
      have : (j : Int) = σw1.loc "i" := by omega
      rw [this]
    · exact inv1_7 j (by omega)
  case post =>
    generalize σ₀.glob.arrs "a" = a at *
    obtain ⟨N, hN⟩ : ∃ N : Nat, σ₀.glob.vars "n" = N := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    obtain ⟨K, hK⟩ : ∃ K : Nat, σ₀.glob.vars "k" = K := ⟨_, (Int.toNat_of_nonneg hpre_5).symm⟩
    rw [hN] at inv1_3 inv1_6 inv1_7 guard1 hlen_a
    rw [hK] at inv1_7
    simp only [Int.toNat_natCast] at inv1_3 hlen_a
    rw [hK, Int.toNat_natCast, hlen_a]
    have hKN : K % N < N := Nat.mod_lt _ (by omega)
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    have e1 := inv1_7 j (by omega)
    have e2 := rotateLeft_rot a (K % N) j (by omega) (by omega)
    rw [List.getElem?_eq_getElem h1, Option.getD_some] at e1
    rw [List.getElem?_eq_getElem h2, Option.getD_some] at e2
    rw [e1, e2, hlen_a, ← Int.natCast_emod, ← Int.natCast_add, ← Int.natCast_emod,
      Int.toNat_natCast]

theorem rotateLeft_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.RotateLeft.spec LHL.Bench.Textbook.RotateLeft.program :=
  .of_main rotateLeft_vc
