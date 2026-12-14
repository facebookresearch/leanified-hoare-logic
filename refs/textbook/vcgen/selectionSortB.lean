open LHL.Vcgen LHL.Bench.Textbook.SelectionSortB

theorem selectionSortB_getD_set (A : List Int) (i : Nat) (v : Int) (k : Nat) :
    (A.set i v)[k]?.getD 0 = if i = k ∧ i < A.length then v else A[k]?.getD 0 := by
  simp only [List.getElem?_set]
  by_cases h1 : i = k
  · subst h1; by_cases h2 : i < A.length <;> simp [h2]
  · simp [h1]

theorem selectionSortB_getD_set_self (A : List Int) (i : Nat) (v : Int) (h : i < A.length) :
    (A.set i v)[i]?.getD 0 = v := by
  rw [selectionSortB_getD_set]; simp [h]

theorem selectionSortB_getD_set_ne (A : List Int) (i : Nat) (v : Int) (k : Nat) (h : i ≠ k) :
    (A.set i v)[k]?.getD 0 = A[k]?.getD 0 := by
  rw [selectionSortB_getD_set]; simp [h]

theorem selectionSortB_set_getD_self (A : List Int) (i : Nat) : A.set i (A[i]?.getD 0) = A := by
  by_cases h : i < A.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by omega)

theorem selectionSortB_sorted (l : List Int)
    (h : ∀ i j : Nat, i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0) :
    List.Pairwise (fun x y => x ≤ y) l := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some] at this

theorem selectionSortB_perm_swap (A : List Int) (i j : Nat) (hi : i < A.length) (hj : j < A.length) :
    ((A.set i (A[j]?.getD 0)).set j (A[i]?.getD 0)).Perm A := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some]
  exact List.set_set_perm hi hj

theorem selectionSortB_ext (l₁ l₂ : List Int) (hl : l₁.length = l₂.length)
    (h : ∀ k < l₁.length, l₁[k]?.getD 0 = l₂[k]?.getD 0) : l₁ = l₂ :=
  List.ext_getElem hl fun k h₁ h₂ => by
    have := h k h₁
    rwa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some,
      Option.getD_some] at this

/-- The placed prefix: every cell of `a[0..p)` is at most every later cell. -/
def selectionSortB_Part (p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (i : Int) < p → i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- `a[mn]` is the minimum of `a[p..q)`. -/
def selectionSortB_Min (p mn q : Int) (l : List Int) : Prop :=
  ∀ k : Nat, p ≤ k → (k : Int) < q → l[mn.toNat]?.getD 0 ≤ l[k]?.getD 0

theorem selectionSortB_min_new (l : List Int) (p mn q : Int) (hq : 0 ≤ q)
    (hlt : l[q.toNat]?.getD 0 < l[mn.toNat]?.getD 0) (h : selectionSortB_Min p mn q l) :
    selectionSortB_Min p q (q + 1) l := by
  intro k h1 h2
  by_cases hk : (k : Int) = q
  · rw [show q.toNat = k by omega]; exact Int.le_refl _
  · exact Int.le_trans (Int.le_of_lt hlt) (h k h1 (by omega))

theorem selectionSortB_min_keep (l : List Int) (p mn q : Int) (hq : 0 ≤ q)
    (hle : l[mn.toNat]?.getD 0 ≤ l[q.toNat]?.getD 0) (h : selectionSortB_Min p mn q l) :
    selectionSortB_Min p mn (q + 1) l := by
  intro k h1 h2
  by_cases hk : (k : Int) = q
  · rw [show k = q.toNat by omega]; exact hle
  · exact h k h1 (by omega)

theorem selectionSortB_part_step (l : List Int) (p mn n q : Int) (hp : 0 ≤ p) (hpm : p ≤ mn)
    (hmn : mn < n) (hn : l.length = n.toNat) (hq : n ≤ q)
    (hpart : selectionSortB_Part p l) (hmin : selectionSortB_Min p mn q l) :
    selectionSortB_Part (p + 1) ((l.set p.toNat (l[mn.toNat]?.getD 0)).set mn.toNat
      (l[p.toNat]?.getD 0)) := by
  intro i j hi hij hj
  simp only [selectionSortB_getD_set, List.length_set] at hj ⊢
  repeat' split
  all_goals first
    | omega
    | exact Int.le_refl _
    | exact hpart _ _ (by omega) (by omega) (by omega)
    | exact hmin _ (by omega) (by omega)
    | (rw [show p.toNat = mn.toNat by omega]; exact hmin _ (by omega) (by omega))

/-- Outer loop. -/
def selectionSortB_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" ∧
  selectionSortB_Part (σ.loc "p") a

/-- Inner loop: the minimum of `a[p..q)` is at `mn`. -/
def selectionSortB_inv2 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  σ.loc "p" ≤ σ.loc "mn" ∧ σ.loc "mn" < σ.loc "q" ∧ σ.loc "q" ≤ σ₀.glob.vars "n" ∧
  selectionSortB_Part (σ.loc "p") a ∧ selectionSortB_Min (σ.loc "p") (σ.loc "mn") (σ.loc "q") a

/-- After the comparison with `a[q]`: the minimum of `a[p..q]` is at `mn`. -/
def selectionSortB_cut : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  σ.loc "p" ≤ σ.loc "mn" ∧ σ.loc "mn" ≤ σ.loc "q" ∧ σ.loc "q" < σ₀.glob.vars "n" ∧
  selectionSortB_Part (σ.loc "p") a ∧
  selectionSortB_Min (σ.loc "p") (σ.loc "mn") (σ.loc "q" + 1) a

set_option vc.grindHeartbeats 0 in
theorem selectionSortB_vc :
    MainVC program [] spec [selectionSortB_inv, selectionSortB_inv2] [some selectionSortB_cut] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, selectionSortB_inv, selectionSortB_inv2,
    selectionSortB_cut]
  vc_intros
  vc_entry
  vc_arith
  all_goals
    generalize σ₀.glob.arrs "a" = A₀ at *
  case _ => intro i j hi hij hj; omega
  case _ =>
    intro k h1 h2
    rw [show (σw1.loc "p").toNat = k by omega]; exact Int.le_refl _
  case _ => refine selectionSortB_min_new (mn := σw2.loc "mn") _ _ _ ?_ ?_ ?_ <;> first | omega | assumption
  case _ => refine selectionSortB_min_keep _ _ _ _ ?_ ?_ ?_ <;> first | omega | assumption
  case _ => refine (selectionSortB_perm_swap _ _ _ ?_ ?_).trans ?_ <;> first | omega | assumption
  case _ =>
    refine selectionSortB_part_step (n := σ₀.glob.vars "n") (q := σw2.loc "q") _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | omega | assumption
  case _ =>
    exact selectionSortB_sorted _ fun i j hij hj => inv1_6 i j (by omega) hij hj

theorem selectionSortB_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.SelectionSortB.spec LHL.Bench.Textbook.SelectionSortB.program :=
  .of_main selectionSortB_vc
