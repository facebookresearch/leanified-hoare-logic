set_option maxRecDepth 20000 in
theorem bvRecHanoi03_not_ok : ¬ Holds BvRecHanoi03.spec BvRecHanoi03.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 400) (hs := [31])
    (σ₀ := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩)
    (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => by simp at h) (by decide)
