open LHL.Vcgen LHL.Bench.Textbook.ReverseInPlaceB

theorem reverseInPlaceB_getD_set (A : List Int) (i : Nat) (v : Int) (k : Nat) :
    (A.set i v)[k]?.getD 0 = if i = k ∧ i < A.length then v else A[k]?.getD 0 := by
  simp only [List.getElem?_set]
  by_cases h1 : i = k
  · subst h1; by_cases h2 : i < A.length <;> simp [h2]
  · simp [h1]

theorem reverseInPlaceB_ext (l₁ l₂ : List Int) (hl : l₁.length = l₂.length)
    (h : ∀ k < l₁.length, l₁[k]?.getD 0 = l₂[k]?.getD 0) : l₁ = l₂ :=
  List.ext_getElem hl fun k h₁ h₂ => by
    have := h k h₁
    rwa [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some,
      Option.getD_some] at this

theorem reverseInPlaceB_getD_reverse (l : List Int) (k : Nat) (hk : k < l.length) :
    l.reverse[k]?.getD 0 = l[l.length - 1 - k]?.getD 0 := by
  rw [List.getElem?_reverse hk]

/-- The loop invariant: `lo + hi = n - 1`, `0 ≤ lo ≤ hi + 1`, the outer cells swapped, the middle untouched. -/
def reverseInPlaceB_inv : Inv := fun σ₀ σ =>
  let a₀ := σ₀.glob.arrs "a"
  let a := σ.glob.arrs "a"
  σ.glob.vars = σ₀.glob.vars ∧ a.length = a₀.length ∧
  σ.loc "lo" + σ.loc "hi" = σ₀.glob.vars "n" - 1 ∧ 0 ≤ σ.loc "lo" ∧
  σ.loc "lo" ≤ σ.loc "hi" + 1 ∧
  (∀ k : Nat, (k : Int) < σ.loc "lo" → a[k]?.getD 0 = a₀[a₀.length - 1 - k]?.getD 0) ∧
  (∀ k : Nat, σ.loc "hi" < k → k < a₀.length → a[k]?.getD 0 = a₀[a₀.length - 1 - k]?.getD 0) ∧
  (∀ k : Nat, σ.loc "lo" ≤ k → (k : Int) ≤ σ.loc "hi" → a[k]?.getD 0 = a₀[k]?.getD 0)

theorem reverseInPlaceB_vc : MainVC program [] spec [reverseInPlaceB_inv] := by
  vc_gen [program, mainBody, spec, LenIs, reverseInPlaceB_inv]
  vc_intros
  vc_entry
  vc_arith
  all_goals
    generalize σw1.glob.arrs "a" = A at *
    generalize σ₀.glob.arrs "a" = A₀ at *
    generalize σw1.loc "lo" = lo at *
    generalize σw1.loc "hi" = hi at *
  case post =>
    refine reverseInPlaceB_ext _ _ (by simp [inv1_2]) fun k hk => ?_
    rw [reverseInPlaceB_getD_reverse _ _ (by omega)]
    by_cases hk' : (k : Int) < lo
    · exact inv1_6 k hk'
    by_cases hk'' : hi < (k : Int)
    · exact inv1_7 k hk'' (by omega)
    rw [inv1_8 k (by omega) (by omega)]
    exact congrArg (fun i : Nat => A₀[i]?.getD 0) (by omega)
  all_goals rw [reverseInPlaceB_getD_set, reverseInPlaceB_getD_set, List.length_set]
  all_goals
    repeat' split
    all_goals first
      | omega
      | (rw [inv1_6 _ ?_] <;> first | omega | exact congrArg (fun i : Nat => A₀[i]?.getD 0) (by omega))
      | (rw [inv1_7 _ ?_ ?_] <;> first | omega | exact congrArg (fun i : Nat => A₀[i]?.getD 0) (by omega))
      | (rw [inv1_8 _ ?_ ?_] <;> first | omega | exact congrArg (fun i : Nat => A₀[i]?.getD 0) (by omega))

theorem reverseInPlaceB_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.ReverseInPlaceB.spec LHL.Bench.Textbook.ReverseInPlaceB.program :=
  .of_main reverseInPlaceB_vc
