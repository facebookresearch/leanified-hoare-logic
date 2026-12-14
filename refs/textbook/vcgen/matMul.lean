open LHL.Vcgen LHL.Bench.Textbook.MatMul

theorem matMul_getD_set (l : List Int) (p j : Nat) (v : Int) (hp : p < l.length) :
    (l.set p v)[j]?.getD 0 = if j = p then v else l[j]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : p = j
  · subst h; simp [hp]
  · simp [h, Ne.symm h]

theorem matMul_idx_lt {n i k : Int} (hi : 0 ≤ i) (hin : i < n) (hk : 0 ≤ k) (hkn : k < n) :
    0 ≤ i * n + k ∧ i * n + k < n * n := by
  have h1 : (0 : Int) ≤ i * n := Int.mul_nonneg hi (by omega)
  have h2 : (i + 1) * n ≤ n * n := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h3 : (i + 1) * n = i * n + n := by rw [Int.add_mul, Int.one_mul]
  omega

/-- Row-major positions with in-range columns are distinct. -/
theorem matMul_idx_inj {n i i' j j' : Int} (hj : 0 ≤ j) (hjn : j < n) (hj' : 0 ≤ j')
    (hjn' : j' < n) (h : i * n + j = i' * n + j') : i = i' ∧ j = j' := by
  rcases Int.lt_trichotomy i i' with hl | rfl | hl
  · have : (i + 1) * n ≤ i' * n := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.one_mul] at this; omega
  · omega
  · have : (i' + 1) * n ≤ i * n := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.one_mul] at this; omega

theorem matMul_toNat_mul_add {i c j : Int} (hi : 0 ≤ i) (hc : 0 ≤ c) (hj : 0 ≤ j) :
    (i * c + j).toNat = i.toNat * c.toNat + j.toNat := by
  obtain ⟨I, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  obtain ⟨C, rfl⟩ := Int.eq_ofNat_of_zero_le hc
  obtain ⟨J, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  simp only [Int.toNat_natCast]
  omega

/-- The dot product of row `i` of `a` with column `j` of `b`, over the first `K` terms. -/
def matMul_dot (a b : List Int) (n i j : Int) (K : Nat) : Int :=
  ((List.range K).map (fun k : Nat =>
    a[(i * n + (k : Int)).toNat]?.getD 0 * b[((k : Int) * n + j).toNat]?.getD 0)).sum

theorem matMul_dot_succ (a b : List Int) (n i j : Int) (K : Nat) :
    matMul_dot a b n i j (K + 1) = matMul_dot a b n i j K +
      a[(i * n + (K : Int)).toNat]?.getD 0 * b[((K : Int) * n + j).toNat]?.getD 0 := by
  simp [matMul_dot, List.range_succ]

/-- The outer invariant: integers, `a`, `b` unchanged, `|c| = n²`, `0 ≤ i ≤ n`, rows
    below `i` computed. -/
def matMul_inv : Inv := fun σ₀ σ =>
  let n := σ₀.glob.vars "n"
  let a := σ₀.glob.arrs "a"
  let b := σ₀.glob.arrs "b"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧ σ.glob.arrs "b" = b ∧
  (σ.glob.arrs "c").length = (n * n).toNat ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  ∀ i' j' : Int, 0 ≤ i' → i' < σ.loc "i" → 0 ≤ j' → j' < n →
    (σ.glob.arrs "c")[(i' * n + j').toNat]?.getD 0 = matMul_dot a b n i' j' n.toNat

/-- The middle invariant: as the outer one with `i < n`, `0 ≤ j ≤ n`, and the cells of
    row `i` below column `j` computed. -/
def matMul_inv2 : Inv := fun σ₀ σ =>
  let n := σ₀.glob.vars "n"
  let a := σ₀.glob.arrs "a"
  let b := σ₀.glob.arrs "b"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧ σ.glob.arrs "b" = b ∧
  (σ.glob.arrs "c").length = (n * n).toNat ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < n ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" ≤ n ∧
  (∀ i' j' : Int, 0 ≤ i' → i' < σ.loc "i" → 0 ≤ j' → j' < n →
    (σ.glob.arrs "c")[(i' * n + j').toNat]?.getD 0 = matMul_dot a b n i' j' n.toNat) ∧
  ∀ j' : Int, 0 ≤ j' → j' < σ.loc "j" →
    (σ.glob.arrs "c")[(σ.loc "i" * n + j').toNat]?.getD 0 = matMul_dot a b n (σ.loc "i") j' n.toNat

/-- The inner invariant: as the middle one with `j < n`, `0 ≤ k ≤ n`, and `acc` the dot
    product over the first `k` terms. -/
def matMul_inv3 : Inv := fun σ₀ σ =>
  let n := σ₀.glob.vars "n"
  let a := σ₀.glob.arrs "a"
  let b := σ₀.glob.arrs "b"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧ σ.glob.arrs "b" = b ∧
  (σ.glob.arrs "c").length = (n * n).toNat ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < n ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" < n ∧
  (∀ i' j' : Int, 0 ≤ i' → i' < σ.loc "i" → 0 ≤ j' → j' < n →
    (σ.glob.arrs "c")[(i' * n + j').toNat]?.getD 0 = matMul_dot a b n i' j' n.toNat) ∧
  (∀ j' : Int, 0 ≤ j' → j' < σ.loc "j" →
    (σ.glob.arrs "c")[(σ.loc "i" * n + j').toNat]?.getD 0 = matMul_dot a b n (σ.loc "i") j' n.toNat) ∧
  0 ≤ σ.loc "k" ∧ σ.loc "k" ≤ n ∧
  σ.loc "acc" = matMul_dot a b n (σ.loc "i") (σ.loc "j") (σ.loc "k").toNat

theorem matMul_vc : MainVC program [] spec [matMul_inv, matMul_inv2, matMul_inv3] := by
  vc_gen [program, mainBody, spec, matMul_inv, matMul_inv2, matMul_inv3]
  vc_intros
  all_goals clear hentry
  vc_arith
  all_goals generalize hn : σ₀.glob.vars "n" = n at *
  case _ =>
    exact (matMul_idx_lt (n := n) inv3_5 inv3_6 (k := σw3.loc "k") (by omega) (by omega)).1
  case _ =>
    have := matMul_idx_lt (n := n) inv3_5 inv3_6 (k := σw3.loc "k") (by omega) (by omega)
    omega
  case _ =>
    exact (matMul_idx_lt (n := n) inv3_11 (by omega) (k := σw2.loc "j") inv3_7 inv3_8).1
  case _ =>
    have := matMul_idx_lt (n := n) inv3_11 (by omega) (k := σw2.loc "j") inv3_7 inv3_8
    omega
  case _ =>
    rw [show (σw3.loc "k" + 1).toNat = (σw3.loc "k").toNat + 1 by omega, matMul_dot_succ,
      Int.toNat_of_nonneg inv3_11, ‹σw3.loc "acc" = _›]
  case _ =>
    exact (matMul_idx_lt (n := n) inv3_5 inv3_6 (k := σw2.loc "j") inv3_7 inv3_8).1
  case _ =>
    have := matMul_idx_lt (n := n) inv3_5 inv3_6 (k := σw2.loc "j") inv3_7 inv3_8
    omega
  case _ =>
    have hb := matMul_idx_lt (n := n) inv3_5 inv3_6 (k := σw2.loc "j") inv3_7 inv3_8
    rw [matMul_getD_set _ _ _ _ (by omega)]
    split
    · have := (matMul_idx_lt (n := n) (i := i') (k := j') (by omega) (by omega) (by omega)
        (by omega)).1
      have := matMul_idx_inj (n := n) (i := i') (i' := σw1.loc "i") (j := j') (j' := σw2.loc "j")
        (by omega) (by omega) inv3_7 inv3_8 (by omega)
      omega
    · exact inv3_9 i' j' (by omega) (by omega) (by omega) (by omega)
  case _ =>
    have hb := matMul_idx_lt (n := n) inv3_5 inv3_6 (k := σw2.loc "j") inv3_7 inv3_8
    rw [matMul_getD_set _ _ _ _ (by omega)]
    split
    · have := (matMul_idx_lt (n := n) (i := σw1.loc "i") (k := j') inv3_5 inv3_6 (by omega)
        (by omega)).1
      have := matMul_idx_inj (n := n) (i := σw1.loc "i") (i' := σw1.loc "i") (j := j')
        (j' := σw2.loc "j") (by omega) (by omega) inv3_7 inv3_8 (by omega)
      rw [this.2, ‹σw3.loc "acc" = _›, show (σw3.loc "k").toNat = n.toNat by omega]
    · exact inv3_10 j' (by omega) (by omega)
  case post =>
    have := inv1_7 i j (by omega) (by omega) (by omega) h_1
    rw [matMul_toNat_mul_add (by omega) (by omega) (by omega), Int.toNat_natCast,
      Int.toNat_natCast] at this
    rw [this, matMul_dot]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [matMul_toNat_mul_add (by omega) (by omega) (by omega),
      matMul_toNat_mul_add (by omega) (by omega) (by omega)]
    simp

theorem matMul_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.MatMul.spec LHL.Bench.Textbook.MatMul.program :=
  .of_main matMul_vc
