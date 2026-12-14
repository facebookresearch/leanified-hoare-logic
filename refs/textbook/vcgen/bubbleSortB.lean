open LHL.Vcgen LHL.Bench.Textbook.BubbleSortB

theorem bubbleSortB_getD_set (A : List Int) (i : Nat) (v : Int) (k : Nat) :
    (A.set i v)[k]?.getD 0 = if i = k ∧ i < A.length then v else A[k]?.getD 0 := by
  simp only [List.getElem?_set]
  by_cases h1 : i = k
  · subst h1; by_cases h2 : i < A.length <;> simp [h2]
  · simp [h1]

theorem bubbleSortB_getD_set_self (A : List Int) (i : Nat) (v : Int) (h : i < A.length) :
    (A.set i v)[i]?.getD 0 = v := by
  rw [bubbleSortB_getD_set]; simp [h]

theorem bubbleSortB_getD_set_ne (A : List Int) (i : Nat) (v : Int) (k : Nat) (h : i ≠ k) :
    (A.set i v)[k]?.getD 0 = A[k]?.getD 0 := by
  rw [bubbleSortB_getD_set]; simp [h]

theorem bubbleSortB_set_getD_self (A : List Int) (i : Nat) : A.set i (A[i]?.getD 0) = A := by
  by_cases h : i < A.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by omega)

theorem bubbleSortB_sorted (l : List Int)
    (h : ∀ i j : Nat, i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0) :
    List.Pairwise (fun x y => x ≤ y) l := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some] at this

theorem bubbleSortB_perm_swap (A : List Int) (i j : Nat) (hi : i < A.length) (hj : j < A.length) :
    ((A.set i (A[j]?.getD 0)).set j (A[i]?.getD 0)).Perm A := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some]
  exact List.set_set_perm hi hj

theorem bubbleSortB_ext (l₁ l₂ : List Int) (hl : l₁.length = l₂.length)
    (h : ∀ k < l₁.length, l₁[k]?.getD 0 = l₂[k]?.getD 0) : l₁ = l₂ :=
  List.ext_getElem hl fun k h₁ h₂ => by
    have := h k h₁
    rwa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some,
      Option.getD_some] at this

/-- The finished suffix: every cell before a cell of `[n - p, n)` is at most it. -/
def bubbleSortB_Suf (n p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) < n → n - p ≤ j → i < j → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- `a[q]` is the maximum of `a[0..q]`. -/
def bubbleSortB_Bub (q : Int) (l : List Int) : Prop :=
  ∀ k : Nat, (k : Int) ≤ q → l[k]?.getD 0 ≤ l[q.toNat]?.getD 0

theorem bubbleSortB_suf_swap (l : List Int) (n p q : Int) (hq : 0 ≤ q) (hb : q + 1 < n - p)
    (h : bubbleSortB_Suf n p l) :
    bubbleSortB_Suf n p ((l.set q.toNat (l[(q + 1).toNat]?.getD 0)).set (q + 1).toNat
      (l[q.toNat]?.getD 0)) := by
  intro i j hj1 hj2 hij
  simp only [bubbleSortB_getD_set, List.length_set]
  repeat' split
  all_goals first | omega | exact h _ _ hj1 hj2 (by omega)

theorem bubbleSortB_bub_swap (l : List Int) (q : Int)
    (hlen : (q + 1).toNat < l.length) (hlt : l[(q + 1).toNat]?.getD 0 < l[q.toNat]?.getD 0)
    (h : bubbleSortB_Bub q l) :
    bubbleSortB_Bub (q + 1) ((l.set q.toNat (l[(q + 1).toNat]?.getD 0)).set (q + 1).toNat
      (l[q.toNat]?.getD 0)) := by
  intro k hk
  simp only [bubbleSortB_getD_set, List.length_set, true_and]
  repeat' split
  all_goals first | omega | exact Int.le_refl _ | exact Int.le_of_lt hlt | exact h _ (by omega)

theorem bubbleSortB_bub_keep (l : List Int) (q : Int)
    (hle : l[q.toNat]?.getD 0 ≤ l[(q + 1).toNat]?.getD 0) (h : bubbleSortB_Bub q l) :
    bubbleSortB_Bub (q + 1) l := by
  intro k hk
  by_cases hk' : (k : Int) = q + 1
  · rw [show (q + 1).toNat = k by omega]; exact Int.le_refl _
  · exact Int.le_trans (h k (by omega)) hle

theorem bubbleSortB_suf_step (l : List Int) (n p q : Int) (hqe : q = n - 1 - p)
    (h : bubbleSortB_Suf n p l) (hb : bubbleSortB_Bub q l) : bubbleSortB_Suf n (p + 1) l := by
  intro i j hj1 hj2 hij
  by_cases hj : (j : Int) = q
  · have := hb i (by omega)
    rwa [show q.toNat = j by omega] at this
  · exact h i j hj1 (by omega) hij

/-- Outer loop. -/
def bubbleSortB_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" ∧
  bubbleSortB_Suf (σ₀.glob.vars "n") (σ.loc "p") a

/-- Inner loop: one bubbling pass, `a[q]` is the maximum so far. -/
def bubbleSortB_inv2 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  0 ≤ σ.loc "q" ∧ σ.loc "q" ≤ σ₀.glob.vars "n" - 1 - σ.loc "p" ∧
  bubbleSortB_Suf (σ₀.glob.vars "n") (σ.loc "p") a ∧ bubbleSortB_Bub (σ.loc "q") a

/-- After the compare-and-swap at `q`: `a[q + 1]` is the maximum of `a[0..q + 1]`. -/
def bubbleSortB_cut : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  0 ≤ σ.loc "q" ∧ σ.loc "q" < σ₀.glob.vars "n" - 1 - σ.loc "p" ∧
  bubbleSortB_Suf (σ₀.glob.vars "n") (σ.loc "p") a ∧ bubbleSortB_Bub (σ.loc "q" + 1) a

set_option vc.grindHeartbeats 0 in
theorem bubbleSortB_vc : MainVC program [] spec [bubbleSortB_inv, bubbleSortB_inv2] [some bubbleSortB_cut] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, bubbleSortB_inv, bubbleSortB_inv2, bubbleSortB_cut]
  vc_intros
  vc_entry
  vc_arith
  all_goals
    generalize σ₀.glob.arrs "a" = A₀ at *
  case _ => intro i j hj1 hj2 hij; omega
  case _ =>
    intro k hk
    rw [show k = (0 : Int).toNat by omega]
    exact Int.le_refl _
  case _ => refine (bubbleSortB_perm_swap _ _ _ ?_ ?_).trans (by assumption) <;> omega
  case _ => refine bubbleSortB_suf_swap _ _ _ _ ?_ ?_ ?_ <;> first | omega | assumption
  case _ => refine bubbleSortB_bub_swap _ _ ?_ ?_ ?_ <;> first | omega | assumption
  case _ => refine bubbleSortB_bub_keep _ _ ?_ ?_ <;> first | omega | assumption
  case _ => refine bubbleSortB_suf_step (q := σw2.loc "q") _ _ _ ?_ ?_ ?_ <;> first | omega | assumption
  case _ =>
    exact bubbleSortB_sorted _ fun i j hij hj => inv1_6 i j (by omega) (by omega) hij

theorem bubbleSortB_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.BubbleSortB.spec LHL.Bench.Textbook.BubbleSortB.program :=
  .of_main bubbleSortB_vc
