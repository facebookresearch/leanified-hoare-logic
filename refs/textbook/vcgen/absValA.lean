open LHL.Vcgen LHL.Bench.Textbook.AbsValA

theorem absValA_vc : MainVC program [] spec [] := by
  vc_gen [program, mainBody, spec]
  vc_intros
  vc_arith

theorem absValA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.AbsValA.spec LHL.Bench.Textbook.AbsValA.program :=
  .of_main absValA_vc
