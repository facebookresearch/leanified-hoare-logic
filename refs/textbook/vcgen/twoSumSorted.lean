open LHL.Vcgen LHL.Bench.Textbook.TwoSumSorted

theorem twoSumSorted_sorted_le {xs : List Int} (h : xs.Pairwise (· ≤ ·)) {i j : Nat}
    (hij : i ≤ j) (hj : j < xs.length) : xs[i]?.getD 0 ≤ xs[j]?.getD 0 := by
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega), Option.getD_some,
    Option.getD_some]
  rcases Nat.lt_or_eq_of_le hij with hlt | rfl
  · exact List.pairwise_iff_getElem.mp h i j (by omega) hj hlt
  · exact Int.le_refl _

/-- No pair with a member outside `[lo, hi]` sums to the target. -/
def twoSumSorted_excl (a : List Int) (t lo hi : Int) : Prop :=
  ∀ i j : Nat, i < j → j < a.length → ((i : Int) < lo ∨ hi < (j : Int)) →
    a[i]?.getD 0 + a[j]?.getD 0 ≠ t

/-- The loop invariant: globals unchanged, `0 ≤ lo ≤ hi + 1`, `hi < n`; either nothing
    found and every pair leaving `[lo, hi]` excluded, or `(lo, hi)` is a solution. -/
def twoSumSorted_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "lo" ∧ σ.loc "hi" < σ₀.glob.vars "n" ∧
  σ.loc "lo" ≤ σ.loc "hi" + 1 ∧
  ((σ.loc "found" = 0 ∧ twoSumSorted_excl a (σ₀.glob.vars "target") (σ.loc "lo") (σ.loc "hi")) ∨
   (σ.loc "found" = 1 ∧ σ.loc "lo" < σ.loc "hi" ∧ (σ.loc "hi").toNat < a.length ∧
     a[(σ.loc "lo").toNat]?.getD 0 + a[(σ.loc "hi").toNat]?.getD 0 = σ₀.glob.vars "target"))

theorem twoSumSorted_vc : MainVC program [] spec [twoSumSorted_inv] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, twoSumSorted_inv]
  vc_intros
  all_goals clear hentry
  vc_arith
  case while1.entry => intro i j _ hj hc; omega
  case while1.inductive.if1_else.if2_then =>
    have hx := (inv1_5.resolve_right (by omega)).2
    refine Or.inl ⟨guard1_2, fun i j hij hj hcase => ?_⟩
    by_cases h1 : (i : Int) < σw1.loc "lo"
    · exact hx i j hij hj (Or.inl h1)
    by_cases h2 : σw1.loc "hi" < (j : Int)
    · exact hx i j hij hj (Or.inr h2)
    obtain rfl : i = (σw1.loc "lo").toNat := by omega
    have := twoSumSorted_sorted_le hpre_2 (i := j) (j := (σw1.loc "hi").toNat) (by omega) (by omega)
    omega
  case while1.inductive.if1_else.if2_else =>
    have hx := (inv1_5.resolve_right (by omega)).2
    refine Or.inl ⟨guard1_2, fun i j hij hj hcase => ?_⟩
    by_cases h1 : (i : Int) < σw1.loc "lo"
    · exact hx i j hij hj (Or.inl h1)
    by_cases h2 : σw1.loc "hi" < (j : Int)
    · exact hx i j hij hj (Or.inr h2)
    obtain rfl : j = (σw1.loc "hi").toNat := by omega
    have := twoSumSorted_sorted_le hpre_2 (i := (σw1.loc "lo").toNat) (j := i) (by omega) (by omega)
    omega
  case post =>
    rcases inv1_5 with ⟨hf, hx⟩ | ⟨hf, h⟩
    · exact Or.inr ⟨hf, fun i j hij hj => hx i j hij hj (by omega)⟩
    · exact Or.inl ⟨hf, inv1_2, h⟩

theorem twoSumSorted_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.TwoSumSorted.spec LHL.Bench.Textbook.TwoSumSorted.program :=
  .of_main twoSumSorted_vc
