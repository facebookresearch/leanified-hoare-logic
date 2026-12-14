open LHL.Vcgen LHL.Bench.Textbook.NaiveMatchA

/-- The outer invariant: globals unchanged, `0 ≤ i`; either nothing found and no
    occurrence below `i`, or `at < i` is the first occurrence. -/
def naiveMatchA_inv : Inv := fun σ₀ σ =>
  let t := σ₀.glob.arrs "t"
  let p := σ₀.glob.arrs "p"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧
  ((σ.loc "at" = -1 ∧ ∀ j : Nat, (j : Int) < σ.loc "i" → ¬ OccursAt t p j) ∨
   (0 ≤ σ.loc "at" ∧ σ.loc "at" < σ.loc "i" ∧ OccursAt t p (σ.loc "at").toNat ∧
     ∀ j : Nat, (j : Int) < σ.loc "at" → ¬ OccursAt t p j))

/-- The inner invariant: as the outer one with nothing found and `i ≤ n - m`,
    `0 ≤ j ≤ m`; `bad = 0` means `p[0..j)` matches at `i`, otherwise some position of
    `p` mismatches. -/
def naiveMatchA_inv2 : Inv := fun σ₀ σ =>
  let t := σ₀.glob.arrs "t"
  let p := σ₀.glob.arrs "p"
  σ.glob = σ₀.glob ∧ σ.loc "at" = -1 ∧ 0 ≤ σ.loc "i" ∧
  σ.loc "i" ≤ σ₀.glob.vars "n" - σ₀.glob.vars "m" ∧
  (∀ j : Nat, (j : Int) < σ.loc "i" → ¬ OccursAt t p j) ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" ≤ σ₀.glob.vars "m" ∧
  (σ.loc "bad" = 0 → ∀ k : Nat, (k : Int) < σ.loc "j" →
    t[(σ.loc "i").toNat + k]?.getD 0 = p[k]?.getD 0) ∧
  (σ.loc "bad" ≠ 0 → ∃ k : Nat, (k : Int) < σ₀.glob.vars "m" ∧
    t[(σ.loc "i").toNat + k]?.getD 0 ≠ p[k]?.getD 0)

theorem naiveMatchA_vc : MainVC program [] spec [naiveMatchA_inv, naiveMatchA_inv2] := by
  vc_gen [program, mainBody, spec, LenIs, naiveMatchA_inv, naiveMatchA_inv2]
  vc_intros
  all_goals clear hentry
  vc_arith
  case if2.in_bounds => clear inv2_8 inv2_9; omega
  case while2.inductive.if2_then =>
    refine ⟨(σw2.loc "j").toNat, by clear inv2_8 inv2_9; omega, ?_⟩
    rwa [show (σw1.loc "i" + σw2.loc "j").toNat = (σw1.loc "i").toNat + (σw2.loc "j").toNat
      by clear inv2_8 inv2_9; omega] at cond2
  case while2.inductive.if2_else =>
    rcases Int.lt_or_le (k : Int) (σw2.loc "j") with h | h
    · exact inv2_8 h_4 k h
    · clear inv2_8 inv2_9
      obtain rfl : k = (σw2.loc "j").toNat := by omega
      rwa [show (σw1.loc "i" + σw2.loc "j").toNat = (σw1.loc "i").toNat + (σw2.loc "j").toNat
        by omega] at cond2
  case while1.inductive.if1_then.if3_then =>
    have h19 := inv2_8 cond3
    clear inv2_8 inv2_9
    refine Or.inr ⟨inv2_3, by omega, ⟨?_, fun k hk => ?_⟩, inv2_5⟩
    · omega
    · simp only [List.getD_eq_getElem?_getD]
      exact h19 k (by omega)
  case while1.inductive.if1_then.if3_else =>
    refine Or.inl ⟨inv2_2, fun j hj hocc => ?_⟩
    rcases Int.lt_or_le (j : Int) (σw1.loc "i") with h | h
    · exact inv2_5 j h hocc
    · obtain rfl : j = (σw1.loc "i").toNat := by omega
      obtain ⟨k, hk, hne⟩ := inv2_9 cond3
      clear inv2_8 inv2_9
      have := hocc.2 k (by omega)
      simp only [List.getD_eq_getElem?_getD] at this
      exact hne this
  case post =>
    rcases inv1_3 with ⟨h8, h9⟩ | ⟨h1, -, h3, h4⟩
    · refine Or.inl ⟨h8, fun j hocc => ?_⟩
      rcases Int.lt_or_le (j : Int) (σw1.loc "i") with h | h
      · exact h9 j h hocc
      · have := hocc.1
        omega
    · exact Or.inr ⟨h1, h3, h4⟩

theorem naiveMatchA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.NaiveMatchA.spec LHL.Bench.Textbook.NaiveMatchA.program :=
  .of_main naiveMatchA_vc
