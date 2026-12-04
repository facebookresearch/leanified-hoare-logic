open LHL.Hoare LHL.Bench.Svd.RecAfterrecB

/-- `f` is only ever called with an argument below `3`: it returns at once,
    and the recursive call and the `FAIL` after it are dead code. -/
def recAfterrecB_fSpec : Contract :=
  Contract.void (fun i => i.2[0]?.getD 0 < 3) (fun _ _ => True)

def recAfterrecB_specs : List (PName × Contract) := [("f", recAfterrecB_fSpec)]

theorem recAfterrecB_ok : LHL.Hoare.ProgramProvable RecAfterrecB.spec RecAfterrecB.program := by
  refine programProvable_of_specs (specs := recAfterrecB_specs) (fun q s hs => ?_)
    ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  · simp only [recAfterrecB_specs, specOf] at hs
    split at hs
    · next hq =>
      cases hs; subst hq
      refine ⟨_, rfl, fun ⟨γ, vs⟩ _ hpre => ?_⟩
      hoare_vcg
      rintro σ rfl
      hoare_simp [recAfterrecB_fSpec] at hpre ⊢
      omega
    · cases hs
  · hoare_vcg
    rintro σ rfl
    hoare_simp [spec, recAfterrecB_fSpec, program, Program.table, tableOf, findProc]
