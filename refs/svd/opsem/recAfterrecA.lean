theorem recAfterrecA_not_ok : ¬ Holds RecAfterrecA.spec RecAfterrecA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 20) (hs := []) (σ₀ := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩)
    (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => by simp at h) (by decide)
