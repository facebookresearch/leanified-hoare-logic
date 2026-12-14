theorem loopsSimple2B_not_ok : ¬ Holds LoopsSimple2B.spec LoopsSimple2B.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 10) (hs := [268435455])
    (σ₀ := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩)
    (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => by simp at h) (by decide)
