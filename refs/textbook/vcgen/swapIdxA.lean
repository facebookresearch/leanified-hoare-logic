open LHL.Vcgen LHL.Bench.Textbook.SwapIdxA

theorem swapIdxA_vc : MainVC program [] spec [] := by
  vc_gen [program, mainBody, spec, LenIs]
  vc_intros
  vc_entry
  vc_arith

theorem swapIdxA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.SwapIdxA.spec LHL.Bench.Textbook.SwapIdxA.program :=
  .of_main swapIdxA_vc
