open LHL.Vcgen LHL.Bench.Textbook.Clamp

theorem clamp_vc : MainVC program [] spec [] := by
  vc_gen [program, mainBody, spec]
  vc_intros
  vc_arith

theorem clamp_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.Clamp.spec LHL.Bench.Textbook.Clamp.program :=
  .of_main clamp_vc
