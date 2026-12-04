open LHL.Vcgen LHL.Bench.Textbook.InsertionSortB

theorem insertionSortB_getD_set (A : List Int) (i : Nat) (v : Int) (k : Nat) :
    (A.set i v)[k]?.getD 0 = if i = k ∧ i < A.length then v else A[k]?.getD 0 := by
  simp only [List.getElem?_set]
  by_cases h1 : i = k
  · subst h1; by_cases h2 : i < A.length <;> simp [h2]
  · simp [h1]

theorem insertionSortB_getD_set_self (A : List Int) (i : Nat) (v : Int) (h : i < A.length) :
    (A.set i v)[i]?.getD 0 = v := by
  rw [insertionSortB_getD_set]; simp [h]

theorem insertionSortB_getD_set_ne (A : List Int) (i : Nat) (v : Int) (k : Nat) (h : i ≠ k) :
    (A.set i v)[k]?.getD 0 = A[k]?.getD 0 := by
  rw [insertionSortB_getD_set]; simp [h]

theorem insertionSortB_set_getD_self (A : List Int) (i : Nat) : A.set i (A[i]?.getD 0) = A := by
  by_cases h : i < A.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by omega)

theorem insertionSortB_sorted (l : List Int)
    (h : ∀ i j : Nat, i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0) :
    List.Pairwise (fun x y => x ≤ y) l := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some] at this

theorem insertionSortB_perm_swap (A : List Int) (i j : Nat) (hi : i < A.length) (hj : j < A.length) :
    ((A.set i (A[j]?.getD 0)).set j (A[i]?.getD 0)).Perm A := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some]
  exact List.set_set_perm hi hj

theorem insertionSortB_ext (l₁ l₂ : List Int) (hl : l₁.length = l₂.length)
    (h : ∀ k < l₁.length, l₁[k]?.getD 0 = l₂[k]?.getD 0) : l₁ = l₂ :=
  List.ext_getElem hl fun k h₁ h₂ => by
    have := h k h₁
    rwa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some,
      Option.getD_some] at this

/-- Moving `a[r]` up into the hole at `r + 1`, the key now virtually at `r`. -/
theorem insertionSortB_perm_shift (l A : List Int) (r : Nat) (key : Int) (h : r + 1 < l.length)
    (hp : (l.set (r + 1) key).Perm A) :
    ((l.set (r + 1) (l[r]?.getD 0)).set r key).Perm A := by
  have hs := insertionSortB_perm_swap (l.set (r + 1) key) r (r + 1) (by simp; omega) (by simp; omega)
  have e : ((l.set (r + 1) key).set r ((l.set (r + 1) key)[r + 1]?.getD 0)).set (r + 1)
      ((l.set (r + 1) key)[r]?.getD 0) = (l.set (r + 1) (l[r]?.getD 0)).set r key := by
    apply insertionSortB_ext _ _ (by simp)
    intro k _
    simp only [insertionSortB_getD_set, List.length_set]
    repeat' split
    all_goals first
      | rfl
      | omega
      | exact congrArg (fun i : Nat => l[i]?.getD 0) (by omega)
      | (simp only [true_and] at *; omega)
  rw [e] at hs
  exact hs.trans hp

/-- The sorted prefix: `a[0..p)` is non-decreasing. -/
def insertionSortB_Pfx (p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) < p → i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- `a[0..p]` without the hole at `h` is non-decreasing. -/
def insertionSortB_Hole (p h : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) ≤ p → i < j → (i : Int) ≠ h → (j : Int) ≠ h → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- The cells of `(h, p]` exceed `key`. -/
def insertionSortB_Above (p h key : Int) (l : List Int) : Prop :=
  ∀ j : Nat, h < j → (j : Int) ≤ p → key < l[j]?.getD 0

theorem insertionSortB_hole_step (l : List Int) (p q : Int) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hlen : (q + 1).toNat < l.length) (hh : insertionSortB_Hole p (q + 1) l) :
    insertionSortB_Hole p q (l.set (q + 1).toNat (l[q.toNat]?.getD 0)) := by
  intro i j hjp hij hi hj
  rw [insertionSortB_getD_set, insertionSortB_getD_set]
  repeat' split
  all_goals first | omega | exact hh _ _ (by omega) (by omega) (by omega) (by omega)

theorem insertionSortB_above_step (l : List Int) (p q key : Int)
    (hlen : (q + 1).toNat < l.length)
    (hgt : key < l[q.toNat]?.getD 0) (ha : insertionSortB_Above p (q + 1) key l) :
    insertionSortB_Above p q key (l.set (q + 1).toNat (l[q.toNat]?.getD 0)) := by
  intro j h1 h2
  rw [insertionSortB_getD_set]
  split
  · exact hgt
  · exact ha j (by omega) h2

theorem insertionSortB_repair (l : List Int) (p q key : Int) (hq : -1 ≤ q) (hqp : q ≤ p - 1)
    (hlen : (q + 1).toNat < l.length)
    (hh : insertionSortB_Hole p (q + 1) l) (ha : insertionSortB_Above p (q + 1) key l)
    (hleft : 0 ≤ q → l[q.toNat]?.getD 0 ≤ key) :
    insertionSortB_Pfx (p + 1) (l.set (q + 1).toNat key) := by
  intro i j hjp hij hjl
  rw [insertionSortB_getD_set, insertionSortB_getD_set]
  have hle : ∀ i : Nat, (i : Int) ≤ q → l[i]?.getD 0 ≤ key := fun i hi => by
    by_cases hiq : (i : Int) = q
    · have := hleft (by omega)
      rwa [show q.toNat = i by omega] at this
    · exact Int.le_trans (hh i q.toNat (by omega) (by omega) (by omega) (by omega)) (hleft (by omega))
  repeat' split
  all_goals first
    | omega
    | exact Int.le_refl _
    | exact hle _ (by omega)
    | exact Int.le_of_lt (ha _ (by omega) (by omega))
    | exact hh _ _ (by omega) (by omega) (by omega) (by omega)

/-- Outer loop. -/
def insertionSortB_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 1 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" + 1 ∧
  insertionSortB_Pfx (σ.loc "p") a

/-- Inner loop: the key is out, the hole is at `q + 1`. -/
def insertionSortB_inv2 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  1 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  -1 ≤ σ.loc "q" ∧ σ.loc "q" ≤ σ.loc "p" - 1 ∧
  (a.set (σ.loc "q" + 1).toNat (σ.loc "key")).Perm (σ₀.glob.arrs "a") ∧
  insertionSortB_Hole (σ.loc "p") (σ.loc "q" + 1) a ∧
  insertionSortB_Above (σ.loc "p") (σ.loc "q" + 1) (σ.loc "key") a

set_option vc.grindHeartbeats 0 in
theorem insertionSortB_vc : MainVC program [] spec [insertionSortB_inv, insertionSortB_inv2] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, insertionSortB_inv, insertionSortB_inv2]
  vc_intros
  vc_entry
  vc_arith
  all_goals
    generalize σ₀.glob.arrs "a" = A₀ at *
  case while1.entry => intro i j hj hij; omega
  case while2.entry => rw [insertionSortB_set_getD_self]; exact inv1_3
  case while2.entry =>
    intro i j hjp hij _ hj
    exact inv1_6 i j (by omega) hij (by omega)
  case while2.entry => intro j h1 h2; omega
  case while2.inductive =>
    rw [show (σw2.loc "q" + 1).toNat = (σw2.loc "q").toNat + 1 by omega] at inv2_7 ⊢
    exact insertionSortB_perm_shift _ _ _ _ (by omega) inv2_7
  case while2.inductive =>
    exact insertionSortB_hole_step _ _ _ ‹0 ≤ σw2.loc "q"› (by omega) (by omega) inv2_8
  case while2.inductive => exact insertionSortB_above_step _ _ _ _ (by omega) guard2_2 inv2_9
  case while1.inductive =>
    exact insertionSortB_repair _ _ _ _ inv2_5 inv2_6 (by omega) inv2_8 inv2_9
      fun h => (guard2.resolve_left (by omega)).2
  case post =>
    exact insertionSortB_sorted _ fun i j hij hj => inv1_6 i j (by omega) hij hj

theorem insertionSortB_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.InsertionSortB.spec LHL.Bench.Textbook.InsertionSortB.program :=
  .of_main insertionSortB_vc
