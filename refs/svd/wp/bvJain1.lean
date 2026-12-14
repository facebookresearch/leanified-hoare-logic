open LHL.WP in
theorem bvJain1_ok : LHL.WP.ProgramProvable BvJain1.spec BvJain1.program := by
  refine programProvable_of_noSpecs ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  wp_steps
  wp_while (fun τ => τ.loc "y" % 2 = 1)
  case init => wp_arith
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    intro τ hI hb
    refine WpD.havocL_seq fun v => ?_
    have h : ¬τ.loc "y" + 2 * (v % 4294967296) = 0 := by omega
    wp_steps [h]
    wp_arith
  case exit =>
    intro τ _ hb
    wp_eval at hb
