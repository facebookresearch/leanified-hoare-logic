open LHL.Vcgen LHL.Bench.Textbook.DivSafeA

theorem divSafeA_vc : MainVC program [] spec [] := by
  vc_gen [program, mainBody, spec]
  vc_intros
  vc_arith

theorem divSafeA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.DivSafeA.spec LHL.Bench.Textbook.DivSafeA.program :=
  .of_main divSafeA_vc
