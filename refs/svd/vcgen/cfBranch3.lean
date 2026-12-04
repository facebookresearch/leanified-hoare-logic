open LHL.Vcgen LHL.Bench.Svd.CfBranch3

/-- The loop invariant: `a` stays `0` (inside the loop `x < y`, so the
    increment of `a` under `y < x` never runs). -/
def cfBranch3_inv : Inv := fun _ σ => σ.loc "a" = 0

theorem cfBranch3_vc : MainVC program [] spec [cfBranch3_inv] := by
  vc_gen [program, mainBody, spec, cfBranch3_inv]
  vc_intros
  vc_arith

theorem cfBranch3_ok : LHL.Vcgen.ProgramProvable CfBranch3.spec CfBranch3.program :=
  .of_main cfBranch3_vc
