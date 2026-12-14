open LHL.Vcgen LHL.Bench.Textbook.SignOf

theorem signOf_vc : MainVC program [] spec [] := by
  vc_gen [program, mainBody, spec]
  vc_intros
  all_goals try (rcases h_2 with ⟨h_a, rfl⟩ | ⟨h_a, rfl⟩)
  all_goals simp [upd]
  all_goals omega

theorem signOf_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.SignOf.spec LHL.Bench.Textbook.SignOf.program :=
  .of_main signOf_vc
