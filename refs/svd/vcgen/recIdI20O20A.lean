theorem recIdI20O20A_not_ok : ¬ Holds RecIdI20O20A.spec RecIdI20O20A.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 400) (hs := [])
    (σ₀ := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩)
    (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => by simp at h) (by decide)
