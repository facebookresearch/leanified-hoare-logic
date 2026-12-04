open LHL.Vcgen LHL.Bench.Textbook.BinaryInsertionSort

theorem binaryInsertionSort_getD_set (A : List Int) (i : Nat) (v : Int) (k : Nat) :
    (A.set i v)[k]?.getD 0 = if i = k ∧ i < A.length then v else A[k]?.getD 0 := by
  simp only [List.getElem?_set]
  by_cases h1 : i = k
  · subst h1; by_cases h2 : i < A.length <;> simp [h2]
  · simp [h1]

theorem binaryInsertionSort_getD_set_self (A : List Int) (i : Nat) (v : Int) (h : i < A.length) :
    (A.set i v)[i]?.getD 0 = v := by
  rw [binaryInsertionSort_getD_set]; simp [h]

theorem binaryInsertionSort_getD_set_ne (A : List Int) (i : Nat) (v : Int) (k : Nat) (h : i ≠ k) :
    (A.set i v)[k]?.getD 0 = A[k]?.getD 0 := by
  rw [binaryInsertionSort_getD_set]; simp [h]

theorem binaryInsertionSort_set_getD_self (A : List Int) (i : Nat) : A.set i (A[i]?.getD 0) = A := by
  by_cases h : i < A.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by omega)

theorem binaryInsertionSort_sorted (l : List Int)
    (h : ∀ i j : Nat, i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0) :
    List.Pairwise (fun x y => x ≤ y) l := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some] at this

theorem binaryInsertionSort_perm_swap (A : List Int) (i j : Nat) (hi : i < A.length) (hj : j < A.length) :
    ((A.set i (A[j]?.getD 0)).set j (A[i]?.getD 0)).Perm A := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some]
  exact List.set_set_perm hi hj

theorem binaryInsertionSort_ext (l₁ l₂ : List Int) (hl : l₁.length = l₂.length)
    (h : ∀ k < l₁.length, l₁[k]?.getD 0 = l₂[k]?.getD 0) : l₁ = l₂ :=
  List.ext_getElem hl fun k h₁ h₂ => by
    have := h k h₁
    rwa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some,
      Option.getD_some] at this

/-- The sorted prefix: `a[0..p)` is non-decreasing. -/
def binaryInsertionSort_Pfx (p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) < p → i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- `a[0..p]` without the hole at `h` is non-decreasing. -/
def binaryInsertionSort_Hole (p h : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) ≤ p → i < j → (i : Int) ≠ h → (j : Int) ≠ h → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- The cells of `[0, lo)` are at most `key`. -/
def binaryInsertionSort_Left (lo key : Int) (l : List Int) : Prop :=
  ∀ k : Nat, (k : Int) < lo → l[k]?.getD 0 ≤ key

/-- The cells of `[lo, p]` other than the hole `h` exceed `key`. -/
def binaryInsertionSort_Right (lo p h key : Int) (l : List Int) : Prop :=
  ∀ k : Nat, lo ≤ k → (k : Int) ≤ p → (k : Int) ≠ h → key < l[k]?.getD 0

/-- Moving `a[r]` up into the hole at `r + 1`, the key now virtually at `r`. -/
theorem binaryInsertionSort_perm_shift (l A : List Int) (r : Nat) (key : Int) (h : r + 1 < l.length)
    (hp : (l.set (r + 1) key).Perm A) :
    ((l.set (r + 1) (l[r]?.getD 0)).set r key).Perm A := by
  have hs := binaryInsertionSort_perm_swap (l.set (r + 1) key) r (r + 1) (by simp; omega)
    (by simp; omega)
  have e : ((l.set (r + 1) key).set r ((l.set (r + 1) key)[r + 1]?.getD 0)).set (r + 1)
      ((l.set (r + 1) key)[r]?.getD 0) = (l.set (r + 1) (l[r]?.getD 0)).set r key := by
    apply binaryInsertionSort_ext _ _ (by simp)
    intro k _
    simp only [binaryInsertionSort_getD_set, List.length_set]
    repeat' split
    all_goals first
      | rfl
      | omega
      | exact congrArg (fun i : Nat => l[i]?.getD 0) (by omega)
      | (simp only [true_and] at *; omega)
  rw [e] at hs
  exact hs.trans hp

theorem binaryInsertionSort_left_up (l : List Int) (lo hi p key : Int) (h0 : 0 ≤ lo) (hlh : lo < hi)
    (hhp : hi ≤ p) (hlen : p < l.length) (hpfx : binaryInsertionSort_Pfx p l)
    (hle : l[((lo + hi) / 2).toNat]?.getD 0 ≤ key) :
    binaryInsertionSort_Left ((lo + hi) / 2 + 1) key l := by
  intro k hk
  by_cases hkm : (k : Int) = (lo + hi) / 2
  · rw [show k = ((lo + hi) / 2).toNat by omega]; exact hle
  · exact Int.le_trans (hpfx k ((lo + hi) / 2).toNat (by omega) (by omega) (by omega)) hle

theorem binaryInsertionSort_right_down (l : List Int) (lo hi p key : Int) (h0 : 0 ≤ lo)
    (hlh : lo < hi) (hlen : p < l.length) (hpfx : binaryInsertionSort_Pfx p l)
    (hgt : key < l[((lo + hi) / 2).toNat]?.getD 0)
    (hr : ∀ k : Nat, hi ≤ k → (k : Int) < p → key < l[k]?.getD 0) :
    ∀ k : Nat, (lo + hi) / 2 ≤ k → (k : Int) < p → key < l[k]?.getD 0 := by
  intro k h1 h2
  by_cases hkm : (k : Int) = (lo + hi) / 2
  · rw [show k = ((lo + hi) / 2).toNat by omega]; omega
  by_cases hkh : hi ≤ (k : Int)
  · exact hr k hkh h2
  · have := hpfx ((lo + hi) / 2).toNat k (by omega) (by omega) (by omega)
    omega

theorem binaryInsertionSort_hole_step (l : List Int) (p q : Int) (hq : 1 ≤ q)
    (hlen : q.toNat < l.length) (hh : binaryInsertionSort_Hole p q l) :
    binaryInsertionSort_Hole p (q - 1) (l.set q.toNat (l[q.toNat - 1]?.getD 0)) := by
  intro i j hjp hij hi hj
  rw [binaryInsertionSort_getD_set, binaryInsertionSort_getD_set]
  repeat' split
  all_goals first | omega | exact hh _ _ (by omega) (by omega) (by omega) (by omega)

theorem binaryInsertionSort_left_step (l : List Int) (lo q key v : Int) (hlq : lo ≤ q - 1)
    (hh : binaryInsertionSort_Left lo key l) :
    binaryInsertionSort_Left lo key (l.set q.toNat v) := by
  intro k hk
  rw [binaryInsertionSort_getD_set_ne _ _ _ _ (by omega)]
  exact hh k hk

theorem binaryInsertionSort_right_step (l : List Int) (lo p q key : Int) (h0 : 0 ≤ lo) (hlq : lo ≤ q - 1)
    (hlen : q.toNat < l.length)
    (hr : binaryInsertionSort_Right lo p q key l) :
    binaryInsertionSort_Right lo p (q - 1) key (l.set q.toNat (l[q.toNat - 1]?.getD 0)) := by
  intro k h1 h2 h3
  rw [binaryInsertionSort_getD_set]
  split
  · exact hr (q.toNat - 1) (by omega) (by omega) (by omega)
  · exact hr k h1 h2 (by omega)

theorem binaryInsertionSort_repair (l : List Int) (lo p key : Int) (h0 : 0 ≤ lo)
    (hlen : lo.toNat < l.length)
    (hh : binaryInsertionSort_Hole p lo l) (hl : binaryInsertionSort_Left lo key l)
    (hr : binaryInsertionSort_Right lo p lo key l) :
    binaryInsertionSort_Pfx (p + 1) (l.set lo.toNat key) := by
  intro i j hjp hij hjl
  rw [binaryInsertionSort_getD_set, binaryInsertionSort_getD_set]
  repeat' split
  all_goals first
    | omega
    | exact hl _ (by omega)
    | exact Int.le_of_lt (hr _ (by omega) (by omega) (by omega))
    | exact hh _ _ (by omega) (by omega) (by omega) (by omega)

/-- Outer loop. -/
def binaryInsertionSort_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 1 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" + 1 ∧
  binaryInsertionSort_Pfx (σ.loc "p") a

/-- The binary search: `a[0..lo)` at most `key`, `a[hi..p)` above it. -/
def binaryInsertionSort_inv2 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 1 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  binaryInsertionSort_Pfx (σ.loc "p") a ∧ σ.loc "key" = a[(σ.loc "p").toNat]?.getD 0 ∧
  0 ≤ σ.loc "lo" ∧ σ.loc "lo" ≤ σ.loc "hi" ∧ σ.loc "hi" ≤ σ.loc "p" ∧
  binaryInsertionSort_Left (σ.loc "lo") (σ.loc "key") a ∧
  (∀ k : Nat, σ.loc "hi" ≤ k → (k : Int) < σ.loc "p" → σ.loc "key" < a[k]?.getD 0)

/-- The shift: the hole moves down from `p` to `lo`. -/
def binaryInsertionSort_inv3 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  1 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  0 ≤ σ.loc "lo" ∧ σ.loc "lo" ≤ σ.loc "q" ∧ σ.loc "q" ≤ σ.loc "p" ∧
  (a.set (σ.loc "q").toNat (σ.loc "key")).Perm (σ₀.glob.arrs "a") ∧
  binaryInsertionSort_Hole (σ.loc "p") (σ.loc "q") a ∧
  binaryInsertionSort_Left (σ.loc "lo") (σ.loc "key") a ∧
  binaryInsertionSort_Right (σ.loc "lo") (σ.loc "p") (σ.loc "q") (σ.loc "key") a

set_option vc.grindHeartbeats 0 in
theorem binaryInsertionSort_vc : MainVC program [] spec
    [binaryInsertionSort_inv, binaryInsertionSort_inv2, binaryInsertionSort_inv3] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, binaryInsertionSort_inv,
    binaryInsertionSort_inv2, binaryInsertionSort_inv3]
  vc_intros
  vc_entry
  vc_arith
  all_goals
    generalize σ₀.glob.arrs "a" = A₀ at *
  case while1.entry => intro i j hj hij; omega
  case while2.entry => intro k hk; omega
  case while2.inductive.if1_then =>
    refine binaryInsertionSort_left_up _ _ _ (σw1.loc "p") _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | omega | assumption
  case while2.inductive.if1_else =>
    refine binaryInsertionSort_right_down (lo := σw2.loc "lo") (hi := σw2.loc "hi") _ (σw1.loc "p") _ ?_ ?_ ?_ ?_ ?_ ?_ k ?_ ?_ <;>
      first | omega | assumption
  case while3.entry => rw [binaryInsertionSort_set_getD_self]; exact inv2_3
  case while3.entry =>
    intro i j hjp hij _ hj
    exact inv2_6 i j (by omega) hij (by omega)
  case while3.entry =>
    intro k h1 h2 h3
    exact inv2_12 k (by omega) (by omega)
  case while3.inductive =>
    rw [show (σw3.loc "q").toNat = (σw3.loc "q").toNat - 1 + 1 by omega] at inv3_8 ⊢
    rw [show (σw3.loc "q").toNat - 1 + 1 - 1 = (σw3.loc "q").toNat - 1 by omega]
    exact binaryInsertionSort_perm_shift _ _ _ _ (by omega) inv3_8
  case while3.inductive =>
    refine binaryInsertionSort_hole_step _ _ _ ?_ ?_ ?_ <;> first | omega | assumption
  case while3.inductive =>
    refine binaryInsertionSort_left_step _ _ _ _ _ ?_ ?_ <;> first | omega | assumption
  case while3.inductive =>
    refine binaryInsertionSort_right_step _ _ _ _ _ ?_ ?_ ?_ ?_ <;> first | omega | assumption
  case while1.inductive =>
    rw [show σw2.loc "lo" = σw3.loc "q" by omega]; exact inv3_8
  case while1.inductive =>
    rw [show σw3.loc "q" = σw2.loc "lo" by omega] at inv3_9 inv3_11
    refine binaryInsertionSort_repair _ _ _ _ ?_ ?_ ?_ ?_ ?_ <;> first | omega | assumption
  case post =>
    exact binaryInsertionSort_sorted _ fun i j hij hj => inv1_6 i j (by omega) hij hj

theorem binaryInsertionSort_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.BinaryInsertionSort.spec LHL.Bench.Textbook.BinaryInsertionSort.program :=
  .of_main binaryInsertionSort_vc
