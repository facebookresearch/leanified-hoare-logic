open LHL.Vcgen LHL.Bench.Textbook.DutchFlag

theorem dutchFlag_getD_set (A : List Int) (i : Nat) (v : Int) (k : Nat) :
    (A.set i v)[k]?.getD 0 = if i = k ∧ i < A.length then v else A[k]?.getD 0 := by
  simp only [List.getElem?_set]
  by_cases h1 : i = k
  · subst h1; by_cases h2 : i < A.length <;> simp [h2]
  · simp [h1]

theorem dutchFlag_getD_set_self (A : List Int) (i : Nat) (v : Int) (h : i < A.length) :
    (A.set i v)[i]?.getD 0 = v := by
  rw [dutchFlag_getD_set]; simp [h]

theorem dutchFlag_getD_set_ne (A : List Int) (i : Nat) (v : Int) (k : Nat) (h : i ≠ k) :
    (A.set i v)[k]?.getD 0 = A[k]?.getD 0 := by
  rw [dutchFlag_getD_set]; simp [h]

theorem dutchFlag_set_getD_self (A : List Int) (i : Nat) : A.set i (A[i]?.getD 0) = A := by
  by_cases h : i < A.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by omega)

theorem dutchFlag_sorted (l : List Int)
    (h : ∀ i j : Nat, i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0) :
    List.Pairwise (fun x y => x ≤ y) l := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some] at this

theorem dutchFlag_perm_swap (A : List Int) (i j : Nat) (hi : i < A.length) (hj : j < A.length) :
    ((A.set i (A[j]?.getD 0)).set j (A[i]?.getD 0)).Perm A := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some]
  exact List.set_set_perm hi hj

theorem dutchFlag_ext (l₁ l₂ : List Int) (hl : l₁.length = l₂.length)
    (h : ∀ k < l₁.length, l₁[k]?.getD 0 = l₂[k]?.getD 0) : l₁ = l₂ :=
  List.ext_getElem hl fun k h₁ h₂ => by
    have := h k h₁
    rwa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some,
      Option.getD_some] at this

/-- The three regions `[0, lo)`, `[lo, mid)`, `(hi, n)` hold 0s, 1s, 2s; every cell is in `[0, 2]`. -/
def dutchFlag_Regions (lo mid hi n : Int) (l : List Int) : Prop :=
  (∀ k : Nat, (k : Int) < lo → l[k]?.getD 0 = 0) ∧
  (∀ k : Nat, lo ≤ k → (k : Int) < mid → l[k]?.getD 0 = 1) ∧
  (∀ k : Nat, hi < k → (k : Int) < n → l[k]?.getD 0 = 2) ∧
  (∀ k : Nat, k < l.length → 0 ≤ l[k]?.getD 0 ∧ l[k]?.getD 0 ≤ 2)

theorem dutchFlag_regions_zero (A : List Int) (lo mid hi n : Int) (h0 : 0 ≤ lo) (hlm : lo ≤ mid)
    (hmh : mid ≤ hi) (hhn : hi < n) (hlen : A.length = n.toNat)
    (hr : dutchFlag_Regions lo mid hi n A) (hv : A[mid.toNat]?.getD 0 = 0) :
    dutchFlag_Regions (lo + 1) (mid + 1) hi n
      ((A.set lo.toNat (A[mid.toNat]?.getD 0)).set mid.toNat (A[lo.toNat]?.getD 0)) := by
  obtain ⟨hZ, hO, hT, hR⟩ := hr
  refine ⟨fun k h1 => ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun k h1 => ?_⟩ <;>
    simp only [dutchFlag_getD_set, List.length_set] at * <;> repeat' split
  all_goals first
    | omega
    | exact hZ _ (by omega)
    | exact hO _ (by omega) (by omega)
    | exact hT _ (by omega) (by omega)
    | exact hR _ (by omega)
    | (rw [show lo.toNat = mid.toNat by omega]; exact hv)

theorem dutchFlag_regions_two (A : List Int) (lo mid hi n : Int) (h0 : 0 ≤ lo) (hlm : lo ≤ mid)
    (hmh : mid ≤ hi) (hhn : hi < n) (hlen : A.length = n.toNat)
    (hr : dutchFlag_Regions lo mid hi n A) (hv : A[mid.toNat]?.getD 0 = 2) :
    dutchFlag_Regions lo mid (hi - 1) n
      ((A.set mid.toNat (A[hi.toNat]?.getD 0)).set hi.toNat (A[mid.toNat]?.getD 0)) := by
  obtain ⟨hZ, hO, hT, hR⟩ := hr
  refine ⟨fun k h1 => ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun k h1 => ?_⟩ <;>
    simp only [dutchFlag_getD_set, List.length_set] at * <;> repeat' split
  all_goals first
    | omega
    | exact hZ _ (by omega)
    | exact hO _ (by omega) (by omega)
    | exact hT _ (by omega) (by omega)
    | exact hR _ (by omega)
    | exact hv

theorem dutchFlag_regions_one (A : List Int) (lo mid hi n : Int)
    (hmh : mid ≤ hi) (hhn : hi < n) (hlen : A.length = n.toNat)
    (hr : dutchFlag_Regions lo mid hi n A) (hv0 : ¬A[mid.toNat]?.getD 0 = 0)
    (hv2 : ¬A[mid.toNat]?.getD 0 = 2) : dutchFlag_Regions lo (mid + 1) hi n A := by
  obtain ⟨hZ, hO, hT, hR⟩ := hr
  refine ⟨hZ, fun k h1 h2 => ?_, hT, hR⟩
  by_cases hk : (k : Int) = mid
  · have := hR mid.toNat (by omega)
    rw [show k = mid.toNat by omega]; omega
  · exact hO k h1 (by omega)

theorem dutchFlag_sorted_of (A : List Int) (lo mid hi n : Int) (hmid : mid = hi + 1)
    (hlen : A.length = n.toNat) (hr : dutchFlag_Regions lo mid hi n A) :
    List.Pairwise (fun x y => x ≤ y) A := by
  obtain ⟨hZ, hO, hT, hR⟩ := hr
  refine dutchFlag_sorted _ fun i j hij hj => ?_
  have v : ∀ k : Nat, k < A.length → ((k : Int) < lo → A[k]?.getD 0 = 0) ∧
      (lo ≤ k → (k : Int) < mid → A[k]?.getD 0 = 1) ∧ (hi < k → A[k]?.getD 0 = 2) ∧
      0 ≤ A[k]?.getD 0 ∧ A[k]?.getD 0 ≤ 2 := fun k hk =>
    ⟨hZ k, hO k, fun h => hT k h (by omega), hR k hk⟩
  have vi := v i (by omega)
  have vj := v j hj
  omega

/-- The loop invariant. -/
def dutchFlag_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "lo" ∧ σ.loc "lo" ≤ σ.loc "mid" ∧
  σ.loc "mid" ≤ σ.loc "hi" + 1 ∧ σ.loc "hi" < σ₀.glob.vars "n" ∧
  dutchFlag_Regions (σ.loc "lo") (σ.loc "mid") (σ.loc "hi") (σ₀.glob.vars "n") a

set_option vc.grindHeartbeats 0 in
theorem dutchFlag_vc : MainVC program [] spec [dutchFlag_inv] [some dutchFlag_inv, some dutchFlag_inv] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, dutchFlag_inv]
  vc_intros
  vc_entry
  vc_arith
  all_goals
    generalize σ₀.glob.arrs "a" = A₀ at *
  case while1.entry =>
    refine ⟨fun k h => by omega, fun k h1 h2 => by omega, fun k h1 h2 => by omega, fun k hk => ?_⟩
    apply hpre_2
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem _
  case if1.cut.then => refine (dutchFlag_perm_swap _ _ _ ?_ ?_).trans ?_ <;> first | omega | assumption
  case if1.cut.then =>
    refine dutchFlag_regions_zero _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | omega | assumption
  case if2.cut.then => refine (dutchFlag_perm_swap _ _ _ ?_ ?_).trans ?_ <;> first | omega | assumption
  case if2.cut.then =>
    refine dutchFlag_regions_two _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | omega | assumption
  case if2.cut.else =>
    refine dutchFlag_regions_one _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | omega | assumption
  case post =>
    exact dutchFlag_sorted_of _ _ _ _ _ (by omega) (by omega) inv1_8

theorem dutchFlag_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.DutchFlag.spec LHL.Bench.Textbook.DutchFlag.program :=
  .of_main dutchFlag_vc
