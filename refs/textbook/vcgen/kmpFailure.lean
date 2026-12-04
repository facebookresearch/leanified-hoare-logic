open LHL.Vcgen LHL.Bench.Textbook.KmpFailure

/-- `L` is the longest border of `p[0..i]`. -/
def kmpFailure_IsFail (p : List Int) (i L : Nat) : Prop :=
  Border p i L ∧ ∀ L', L < L' → L' ≤ i → ¬ Border p i L'

/-- `k` is a border of `p[0..i-1]`, and no longer border extends by `p[i]`. -/
def kmpFailure_Fallback (p : List Int) (i k : Nat) : Prop :=
  Border p (i - 1) k ∧
    ∀ L', k < L' → L' ≤ i - 1 → Border p (i - 1) L' → p[L']?.getD 0 ≠ p[i]?.getD 0

theorem kmpFailure_at (p : List Int) (k : Nat) : at! p k = p[k]?.getD 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem kmpFailure_bd_nest {p : List Int} {i L1 L2 : Nat}
    (h2 : Border p i L2) (h1 : Border p (L2 - 1) L1) : Border p i L1 := by
  obtain ⟨hL2, e2⟩ := h2
  obtain ⟨hL1, e1⟩ := h1
  refine ⟨by omega, fun j hj => ?_⟩
  have k1 := e1 j hj
  have k2 := e2 (L2 - L1 + j) (by omega)
  rw [k1, show L2 - 1 - L1 + 1 + j = L2 - L1 + j by omega, k2,
    show i - L2 + 1 + (L2 - L1 + j) = i - L1 + 1 + j by omega]

theorem kmpFailure_bd_sub {p : List Int} {i L1 L2 : Nat}
    (h2 : Border p i L2) (h1 : Border p i L1) (hlt : L1 < L2) : Border p (L2 - 1) L1 := by
  obtain ⟨hL2, e2⟩ := h2
  obtain ⟨hL1, e1⟩ := h1
  refine ⟨by omega, fun j hj => ?_⟩
  have k1 := e1 j hj
  have k2 := e2 (L2 - L1 + j) (by omega)
  rw [show L2 - 1 - L1 + 1 + j = L2 - L1 + j by omega, k2,
    show i - L2 + 1 + (L2 - L1 + j) = i - L1 + 1 + j by omega, k1]

theorem kmpFailure_bd_ext {p : List Int} {i k : Nat} (hb : Border p i k)
    (heq : at! p k = at! p (i + 1)) : Border p (i + 1) (k + 1) := by
  obtain ⟨hk, e⟩ := hb
  refine ⟨by omega, fun j hj => ?_⟩
  rcases Nat.lt_or_ge j k with h | h
  · rw [e j h, show i - k + 1 + j = i + 1 - (k + 1) + 1 + j by omega]
  · obtain rfl : j = k := by omega
    rw [heq, show i + 1 - (j + 1) + 1 + j = i + 1 by omega]

theorem kmpFailure_bd_shrink {p : List Int} {i L : Nat} (hb : Border p (i + 1) L) (hL : 1 ≤ L) :
    Border p i (L - 1) ∧ at! p (L - 1) = at! p (i + 1) := by
  obtain ⟨hLi, e⟩ := hb
  refine ⟨⟨by omega, fun j hj => ?_⟩, ?_⟩
  · rw [e j (by omega), show i + 1 - L + 1 + j = i - (L - 1) + 1 + j by omega]
  · rw [e (L - 1) (by omega), show i + 1 - L + 1 + (L - 1) = i + 1 by omega]

theorem kmpFailure_fallback_step {P : List Int} {i k k' : Nat}
    (hf : kmpFailure_Fallback P i k) (hk : 1 ≤ k)
    (hne : ¬ P[k]?.getD 0 = P[i]?.getD 0) (hfk : kmpFailure_IsFail P (k - 1) k') :
    kmpFailure_Fallback P i k' := by
  obtain ⟨hb, hmax⟩ := hf
  obtain ⟨hfb, hfm⟩ := hfk
  refine ⟨kmpFailure_bd_nest hb hfb, fun L' h1 h2 hbL => ?_⟩
  rcases Nat.lt_trichotomy L' k with h | h | h
  · exact absurd (kmpFailure_bd_sub hb hbL h) (hfm L' h1 (by omega))
  · rw [h]; exact hne
  · exact hmax L' h h2 hbL

theorem kmpFailure_fail_hit {P : List Int} {i k : Nat} (hi : 1 ≤ i)
    (hf : kmpFailure_Fallback P i k) (heq : P[k]?.getD 0 = P[i]?.getD 0) :
    kmpFailure_IsFail P i (k + 1) := by
  obtain ⟨hb, hmax⟩ := hf
  have hi1 : i - 1 + 1 = i := by omega
  refine ⟨?_, fun L' h1 h2 hbL => ?_⟩
  · have hx := kmpFailure_bd_ext hb (by rw [kmpFailure_at, kmpFailure_at, hi1]; exact heq)
    rwa [hi1] at hx
  · obtain ⟨hb', heq'⟩ := kmpFailure_bd_shrink (p := P) (i := i - 1) (L := L') (by rwa [hi1]) (by omega)
    rw [hi1, kmpFailure_at, kmpFailure_at] at heq'
    exact hmax (L' - 1) (by omega) (by omega) hb' heq'

theorem kmpFailure_fail_miss {P : List Int} {i : Nat} (hi : 1 ≤ i)
    (hf : kmpFailure_Fallback P i 0) (hne : ¬ P[0]?.getD 0 = P[i]?.getD 0) :
    kmpFailure_IsFail P i 0 := by
  obtain ⟨-, hmax⟩ := hf
  have hi1 : i - 1 + 1 = i := by omega
  refine ⟨⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, fun L' h1 h2 hbL => ?_⟩
  obtain ⟨hb', heq'⟩ := kmpFailure_bd_shrink (p := P) (i := i - 1) (L := L') (by rwa [hi1]) (by omega)
  rw [hi1, kmpFailure_at, kmpFailure_at] at heq'
  rcases Nat.eq_zero_or_pos (L' - 1) with h | h
  · rw [h] at heq'; exact hne heq'
  · exact hmax (L' - 1) h (by omega) hb' heq'

/-- The outer loop: `f[0..i)` holds the failure values, `kk = f[i - 1]`. -/
def kmpFailure_inv : Inv := fun σ₀ σ =>
  let P := σ.glob.arrs "p"
  let F := σ.glob.arrs "f"
  let m := σ.glob.vars "m"
  let i := σ.loc "i"
  m = σ₀.glob.vars "m" ∧ P = σ₀.glob.arrs "p" ∧ P.length = m.toNat ∧ F.length = m.toNat ∧
  1 ≤ i ∧ i ≤ m ∧ σ.loc "kk" = F[i.toNat - 1]?.getD 0 ∧
  ∀ j < i.toNat, 0 ≤ F[j]?.getD 0 ∧ kmpFailure_IsFail P j (F[j]?.getD 0).toNat

/-- The fallback loop: `kk` is a fallback border for position `i`. -/
def kmpFailure_inv2 : Inv := fun σ₀ σ =>
  let P := σ.glob.arrs "p"
  let F := σ.glob.arrs "f"
  let m := σ.glob.vars "m"
  let i := σ.loc "i"
  m = σ₀.glob.vars "m" ∧ P = σ₀.glob.arrs "p" ∧ P.length = m.toNat ∧ F.length = m.toNat ∧
  1 ≤ i ∧ i < m ∧ 0 ≤ σ.loc "kk" ∧
  (∀ j < i.toNat, 0 ≤ F[j]?.getD 0 ∧ kmpFailure_IsFail P j (F[j]?.getD 0).toNat) ∧
  kmpFailure_Fallback P i.toNat (σ.loc "kk").toNat

/-- After the test: `kk` is the failure value of position `i`. -/
def kmpFailure_cut : Inv := fun σ₀ σ =>
  let P := σ.glob.arrs "p"
  let F := σ.glob.arrs "f"
  let m := σ.glob.vars "m"
  let i := σ.loc "i"
  m = σ₀.glob.vars "m" ∧ P = σ₀.glob.arrs "p" ∧ P.length = m.toNat ∧ F.length = m.toNat ∧
  1 ≤ i ∧ i < m ∧ 0 ≤ σ.loc "kk" ∧
  (∀ j < i.toNat, 0 ≤ F[j]?.getD 0 ∧ kmpFailure_IsFail P j (F[j]?.getD 0).toNat) ∧
  kmpFailure_IsFail P i.toNat (σ.loc "kk").toNat

theorem kmpFailure_vc :
    MainVC program [] spec [kmpFailure_inv, kmpFailure_inv2] [some kmpFailure_cut] := by
  vc_gen [program, mainBody, spec, LenIs, kmpFailure_inv, kmpFailure_inv2, kmpFailure_cut]
  vc_intros
  all_goals clear hentry
  vc_arith
  case while1.entry =>
    rw [List.getElem?_set_self (by omega)]
    exact ⟨⟨Nat.zero_le 0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
      fun L' h1 h2 => absurd h2 (by omega)⟩
  case while2.entry =>
    obtain ⟨-, hfk⟩ := inv1_8 ((σw1.loc "i").toNat - 1) (by omega)
    rw [← inv1_7] at hfk
    exact ⟨hfk.1, fun L' h1 h2 hbL => absurd hbL (hfk.2 L' h1 h2)⟩
  case while2.in_bounds => have := inv2_9.1.1; omega
  case assign3.in_bounds => have := inv2_9.1.1; omega
  case while2.inductive => have := inv2_9.1.1; exact (inv2_8 _ (by omega)).1
  case while2.inductive =>
    have := inv2_9.1.1
    exact kmpFailure_fallback_step inv2_9 (by omega) guard2_2 (inv2_8 _ (by omega)).2
  case if1.in_bounds => have := inv2_9.1.1; omega
  case if1.cut.then =>
    rw [show (σw2.loc "kk" + 1).toNat = (σw2.loc "kk").toNat + 1 by omega]
    exact kmpFailure_fail_hit (by omega) inv2_9 cond1
  case if1.cut.else =>
    have hz : (σw2.loc "kk").toNat = 0 := by omega
    rw [hz] at inv2_9 cond1 ⊢
    exact kmpFailure_fail_miss (by omega) inv2_9 cond1
  all_goals try (
    have hi : (σw1.loc "i").toNat < (σw1.glob.arrs "f").length := by omega
    rw [show (σw1.loc "i" + 1).toNat - 1 = (σw1.loc "i").toNat by omega,
      List.getElem?_set_self hi]; rfl)
  all_goals try (
    have hi : (σw1.loc "i").toNat < (σw1.glob.arrs "f").length := by omega
    by_cases hj : j = (σw1.loc "i").toNat
    · subst hj; rw [List.getElem?_set_self hi]
      simp only [Option.getD_some]; assumption
    · rw [List.getElem?_set_ne (Ne.symm hj)]
      have := cut1_8 j (by omega)
      first | exact this.1 | exact this.2)
  case post => exact (inv1_8 i (by omega)).2.1
  case post => exact (inv1_8 i (by omega)).2.2 L' ‹_› ‹_›

theorem kmpFailure_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.KmpFailure.spec LHL.Bench.Textbook.KmpFailure.program :=
  .of_main kmpFailure_vc
