open LHL.Vcgen LHL.Bench.Textbook.BinarySearchA

theorem binarySearchA_sorted_le {xs : List Int} (h : xs.Pairwise (· ≤ ·)) {i j : Nat}
    (hij : i ≤ j) (hj : j < xs.length) : xs[i]?.getD 0 ≤ xs[j]?.getD 0 := by
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega), Option.getD_some,
    Option.getD_some]
  rcases Nat.lt_or_eq_of_le hij with hlt | rfl
  · exact List.pairwise_iff_getElem.mp h i j (by omega) hj hlt
  · exact Int.le_refl _

/-- The loop invariant: globals unchanged, `0 ≤ lo`, `hi < n`; either `idx = -1` and
    every hit lies in `[lo, hi]`, or `idx` is a hit. -/
def binarySearchA_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "lo" ∧ σ.loc "hi" < σ₀.glob.vars "n" ∧
  ((σ.loc "idx" = -1 ∧ ∀ k : Nat, k < a.length → a[k]?.getD 0 = σ₀.glob.vars "key" →
      σ.loc "lo" ≤ k ∧ (k : Int) ≤ σ.loc "hi") ∨
   (0 ≤ σ.loc "idx" ∧ (σ.loc "idx").toNat < a.length ∧
      a[(σ.loc "idx").toNat]?.getD 0 = σ₀.glob.vars "key"))

theorem binarySearchA_vc : MainVC program [] spec [binarySearchA_inv] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, binarySearchA_inv]
  vc_intros
  vc_entry
  vc_arith
  case post =>
    rcases inv1_4 with ⟨hi, hk⟩ | h
    · refine Or.inl ⟨hi, fun hmem => ?_⟩
      obtain ⟨k, hk', hkv⟩ := List.getElem_of_mem hmem
      have := hk k hk' (by rw [List.getElem?_eq_getElem hk', Option.getD_some]; exact hkv)
      omega
    · exact Or.inr h
  case while1.inductive.if1_else.if2_then =>
    have ⟨hi, hk⟩ := inv1_4.resolve_right (by omega)
    refine Or.inl ⟨hi, fun k hk' hkv => ?_⟩
    have := hk k hk' hkv
    refine ⟨?_, this.2⟩
    refine Int.not_lt.mp fun hkm => ?_
    have := binarySearchA_sorted_le hpre_2 (i := k) (j := ((σw1.loc "lo" + σw1.loc "hi") / 2).toNat)
      (by omega) (by omega)
    omega
  case while1.inductive.if1_else.if2_else =>
    have ⟨hi, hk⟩ := inv1_4.resolve_right (by omega)
    refine Or.inl ⟨hi, fun k hk' hkv => ?_⟩
    have := hk k hk' hkv
    refine ⟨this.1, ?_⟩
    refine Int.not_lt.mp fun hkm => ?_
    have := binarySearchA_sorted_le hpre_2 (j := k) (i := ((σw1.loc "lo" + σw1.loc "hi") / 2).toNat)
      (by omega) (by omega)
    omega

theorem binarySearchA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.BinarySearchA.spec LHL.Bench.Textbook.BinarySearchA.program :=
  .of_main binarySearchA_vc
