/-- `t = p = [0]`: the pattern occurs at `0`, the program answers `-1`. -/
theorem naiveMatchB_not_ok : ¬ Holds LHL.Bench.Textbook.NaiveMatchB.spec LHL.Bench.Textbook.NaiveMatchB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 200) (hs := [])
    (σ₀ := ⟨⟨upd (upd (fun _ => 0) "n" 1) "m" 1, upd (upd (fun _ => []) "t" [0]) "p" [0]⟩, fun _ => 0⟩)
    (bad := fun e => decide (e.state.lv "at" = -1))
    rfl
    ⟨_, _, rfl, fun ga => by
      by_cases h0 : ga = "t"
      · subst h0; decide
      by_cases h1 : ga = "p"
      · subst h1; decide
      simp [upd, findSize, LHL.Bench.Textbook.NaiveMatchB.program, h0, Ne.symm h0, h1, Ne.symm h1]⟩
    (by simp [LHL.Bench.Textbook.NaiveMatchB.spec, State.gv, State.arr, upd, LHL.Bench.Textbook.NaiveMatchB.LenIs])
    (fun e hb hpost => by
      simp at hb; rcases hpost.1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact h 0 (by simp [LHL.Bench.Textbook.NaiveMatchB.OccursAt, State.arr, upd])
      · omega)
    (by decide)
