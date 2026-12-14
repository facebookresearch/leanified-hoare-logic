open LHL.Vcgen LHL.Bench.Textbook.FirstTwoSum

theorem firstTwoSum_vc : MainVC program [] spec [] := by
  vc_gen [program, mainBody, spec, LenIs]
  vc_intros
  vc_entry
  vc_arith

theorem firstTwoSum_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.FirstTwoSum.spec LHL.Bench.Textbook.FirstTwoSum.program :=
  .of_main firstTwoSum_vc
