open LHL.Vcgen LHL.Bench.Textbook.Median3

/-- Every arrangement in which `m` sits between the other two. -/
theorem median3_P (x y z m : Int)
    (h : (m = x ∧ (y ≤ x ∧ x ≤ z ∨ z ≤ x ∧ x ≤ y)) ∨ (m = y ∧ (x ≤ y ∧ y ≤ z ∨ z ≤ y ∧ y ≤ x)) ∨
      (m = z ∧ (x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x))) :
    ∃ p q, [p, m, q].Perm [x, y, z] ∧ p ≤ m ∧ m ≤ q := by
  rcases h with ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨y, z, by simp [List.perm_iff_count, List.count_cons]; intro a; ac_rfl, h1, h2⟩
  · exact ⟨z, y, by simp [List.perm_iff_count, List.count_cons]; intro a; ac_rfl, h1, h2⟩
  · exact ⟨x, z, List.Perm.refl _, h1, h2⟩
  · exact ⟨z, x, by simp [List.perm_iff_count, List.count_cons]; intro a; ac_rfl, h1, h2⟩
  · exact ⟨x, y, by simp [List.perm_iff_count, List.count_cons]; intro a; ac_rfl, h1, h2⟩
  · exact ⟨y, x, by simp [List.perm_iff_count, List.count_cons]; intro a; ac_rfl, h1, h2⟩

theorem median3_vc : MainVC program [] spec [] := by
  vc_gen [program, mainBody, spec]
  vc_intros
  all_goals exact median3_P _ _ _ _ (by omega)

theorem median3_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.Median3.spec LHL.Bench.Textbook.Median3.program :=
  .of_main median3_vc
