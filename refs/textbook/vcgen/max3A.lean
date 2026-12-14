open LHL.Vcgen LHL.Bench.Textbook.Max3A

theorem max3A_vc : MainVC program [] spec [] := by
  vc_gen [program, mainBody, spec, IsMax]
  vc_intros
  vc_arith

theorem max3A_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.Max3A.spec LHL.Bench.Textbook.Max3A.program :=
  .of_main max3A_vc
