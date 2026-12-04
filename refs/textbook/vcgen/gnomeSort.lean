open LHL.Vcgen LHL.Bench.Textbook.GnomeSort

theorem gnomeSort_getD_set (A : List Int) (i : Nat) (v : Int) (k : Nat) :
    (A.set i v)[k]?.getD 0 = if i = k ∧ i < A.length then v else A[k]?.getD 0 := by
  simp only [List.getElem?_set]
  by_cases h1 : i = k
  · subst h1; by_cases h2 : i < A.length <;> simp [h2]
  · simp [h1]

theorem gnomeSort_getD_set_self (A : List Int) (i : Nat) (v : Int) (h : i < A.length) :
    (A.set i v)[i]?.getD 0 = v := by
  rw [gnomeSort_getD_set]; simp [h]

theorem gnomeSort_getD_set_ne (A : List Int) (i : Nat) (v : Int) (k : Nat) (h : i ≠ k) :
    (A.set i v)[k]?.getD 0 = A[k]?.getD 0 := by
  rw [gnomeSort_getD_set]; simp [h]

theorem gnomeSort_set_getD_self (A : List Int) (i : Nat) : A.set i (A[i]?.getD 0) = A := by
  by_cases h : i < A.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, List.set_getElem_self]
  · exact List.set_eq_of_length_le (by omega)

theorem gnomeSort_sorted (l : List Int)
    (h : ∀ i j : Nat, i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0) :
    List.Pairwise (fun x y => x ≤ y) l := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h i j hij hj
  rwa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some] at this

theorem gnomeSort_perm_swap (A : List Int) (i j : Nat) (hi : i < A.length) (hj : j < A.length) :
    ((A.set i (A[j]?.getD 0)).set j (A[i]?.getD 0)).Perm A := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Option.getD_some]
  exact List.set_set_perm hi hj

theorem gnomeSort_ext (l₁ l₂ : List Int) (hl : l₁.length = l₂.length)
    (h : ∀ k < l₁.length, l₁[k]?.getD 0 = l₂[k]?.getD 0) : l₁ = l₂ :=
  List.ext_getElem hl fun k h₁ h₂ => by
    have := h k h₁
    rwa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some,
      Option.getD_some] at this

/-- The sorted prefix: `a[0..p)` is non-decreasing. -/
def gnomeSort_Pfx (p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, i < j → (j : Int) < p → l[i]?.getD 0 ≤ l[j]?.getD 0

theorem gnomeSort_pfx_step (l : List Int) (p : Int) (hp : 1 ≤ p)
    (hle : l[p.toNat - 1]?.getD 0 ≤ l[p.toNat]?.getD 0) (h : gnomeSort_Pfx p l) :
    gnomeSort_Pfx (p + 1) l := by
  intro i j hij hj
  by_cases hjp : (j : Int) = p
  · rw [show j = p.toNat by omega]
    by_cases hi : i = p.toNat - 1
    · rw [hi]; exact hle
    · exact Int.le_trans (h i (p.toNat - 1) (by omega) (by omega)) hle
  · exact h i j hij (by omega)

theorem gnomeSort_pfx_swap (l : List Int) (p : Int) (h : gnomeSort_Pfx p l) :
    gnomeSort_Pfx (p - 1) ((l.set p.toNat (l[p.toNat - 1]?.getD 0)).set (p.toNat - 1)
      (l[p.toNat]?.getD 0)) := by
  intro i j hij hj
  rw [gnomeSort_getD_set_ne _ _ _ _ (by omega), gnomeSort_getD_set_ne _ _ _ _ (by omega),
    gnomeSort_getD_set_ne _ _ _ _ (by omega), gnomeSort_getD_set_ne _ _ _ _ (by omega)]
  exact h i j hij (by omega)

/-- The loop invariant. -/
def gnomeSort_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" ∧
  gnomeSort_Pfx (σ.loc "p") a

set_option vc.grindHeartbeats 0 in
theorem gnomeSort_vc : MainVC program [] spec [gnomeSort_inv] [some gnomeSort_inv] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, gnomeSort_inv]
  vc_intros
  vc_entry
  vc_arith
  all_goals
    generalize σ₀.glob.arrs "a" = A₀ at *
  case while1.entry => intro i j hij hj; omega
  case if1.cut.then =>
    rcases cond1 with h | ⟨h0, h⟩
    · intro i j hij hj; omega
    · refine gnomeSort_pfx_step _ _ ?_ h ?_ <;> first | omega | assumption
  case if1.cut.else => refine (gnomeSort_perm_swap _ _ _ ?_ ?_).trans ?_ <;> first | omega | assumption
  case if1.cut.else => exact gnomeSort_pfx_swap _ _ inv1_6
  case post =>
    exact gnomeSort_sorted _ fun i j hij hj => inv1_6 i j hij (by omega)

theorem gnomeSort_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.GnomeSort.spec LHL.Bench.Textbook.GnomeSort.program :=
  .of_main gnomeSort_vc
