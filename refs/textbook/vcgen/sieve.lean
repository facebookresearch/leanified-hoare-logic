open LHL.Vcgen LHL.Bench.Textbook.Sieve

/-- `i` has a divisor `d` with `2 ≤ d < p` and `d² ≤ i`: the sieve struck it before `p`. -/
def sieve_Struck (p i : Int) : Prop := ∃ d, 2 ≤ d ∧ d < p ∧ d ∣ i ∧ d * d ≤ i

theorem sieve_lt_of_sq_lt {d p : Int} (hd : 0 ≤ d) (hp : 0 ≤ p) (h : d * d < p * p) : d < p := by
  rcases Int.lt_or_le d p with hlt | hle
  · exact hlt
  · exact absurd (Int.lt_of_lt_of_le h (Int.mul_le_mul hle hle hp hd)) (Int.lt_irrefl _)

theorem sieve_self_lt_sq {d : Int} (h : 2 ≤ d) : d < d * d := by
  have := Int.mul_lt_mul_of_pos_left (a := 1) (b := d) (c := d) (by omega) (by omega)
  simpa using this

theorem sieve_not_struck_of_prime {p i : Int} (hp : Prime i) : ¬ sieve_Struck p i := by
  intro ⟨d, hd2, _, hdvd, _⟩
  have h1 : d < d * d := sieve_self_lt_sq hd2
  exact hp.2 d (by omega) (by omega) hdvd

theorem sieve_prime_of_not_struck {p i : Int} (h2 : 2 ≤ i) (hp0 : 0 ≤ p)
    (hlt : i < p * p) (h : ¬ sieve_Struck p i) : Prime i := by
  refine ⟨h2, fun e he1 hei hdvd => ?_⟩
  obtain ⟨c, hc⟩ := hdvd
  have hc2 : 2 ≤ c := by
    rcases Int.lt_or_le c 2 with hlo | hhi
    · rcases Int.lt_or_le c 1 with h1 | h1
      · have hle : e * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        rw [← hc] at hle; omega
      · have hc1 : c = 1 := by omega
        rw [hc1, Int.mul_one] at hc; omega
    · exact hhi
  rcases Int.lt_or_le i (e * e) with hgt | hle
  · have hlt' : e * c < e * e := by rw [← hc]; exact hgt
    have hce : c < e := Int.lt_of_mul_lt_mul_left hlt' (by omega)
    have hmono : c * c ≤ c * e := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hce) (by omega)
    have hce' : c * e = i := by rw [Int.mul_comm]; exact hc.symm
    have hcc : c * c ≤ i := hce' ▸ hmono
    exact h ⟨c, hc2, sieve_lt_of_sq_lt (by omega) hp0 (Int.lt_of_le_of_lt hcc hlt),
      ⟨e, by rw [hc]; exact Int.mul_comm e c⟩, hcc⟩
  · exact h ⟨e, by omega, sieve_lt_of_sq_lt (by omega) hp0 (Int.lt_of_le_of_lt hle hlt), ⟨c, hc⟩, hle⟩

theorem sieve_struck_succ {p i : Int} (hp2 : 2 ≤ p) :
    sieve_Struck (p + 1) i ↔ sieve_Struck p i ∨ (p ∣ i ∧ p * p ≤ i) := by
  constructor
  · intro ⟨d, h2, hlt, hdvd, hsq⟩
    rcases Int.lt_or_le d p with h | h
    · exact .inl ⟨d, h2, h, hdvd, hsq⟩
    · obtain rfl : d = p := by omega
      exact .inr ⟨hdvd, hsq⟩
  · rintro (⟨d, h2, hlt, hdvd, hsq⟩ | ⟨hdvd, hsq⟩)
    · exact ⟨d, h2, by omega, hdvd, hsq⟩
    · exact ⟨p, hp2, by omega, hdvd, hsq⟩

theorem sieve_struck_of_struck_self {p i : Int} (hp2 : 2 ≤ p)
    (hself : sieve_Struck p p) (hdvd : p ∣ i) (hsq : p * p ≤ i) : sieve_Struck p i := by
  obtain ⟨e, he2, hep, hedvd, hesq⟩ := hself
  have hpi : p ≤ i := Int.le_of_lt (Int.lt_of_lt_of_le (sieve_self_lt_sq hp2) hsq)
  exact ⟨e, he2, hep, Int.dvd_trans hedvd hdvd, Int.le_trans hesq hpi⟩

theorem sieve_not_struck_two (i : Int) : ¬ sieve_Struck 2 i := by
  rintro ⟨d, h2, hlt, -, -⟩; omega

/-- The initialising loop: `isP[0..i)` all `1`. -/
def sieve_inv1 : Inv := fun σ₀ σ =>
  let N := σ.glob.vars "n"
  let P := σ.glob.arrs "isP"
  N = σ₀.glob.vars "n" ∧ 2 ≤ N ∧ P.length = N.toNat ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ N ∧
  ∀ j : Int, 0 ≤ j → j < σ.loc "i" → P[j.toNat]?.getD 0 = 1

/-- The loop over `p`: the cells struck so far are exactly the non-primes below `p²`. -/
def sieve_inv2 : Inv := fun σ₀ σ =>
  let N := σ.glob.vars "n"
  let P := σ.glob.arrs "isP"
  let p := σ.loc "p"
  N = σ₀.glob.vars "n" ∧ 2 ≤ N ∧ P.length = N.toNat ∧ 2 ≤ p ∧
  (∀ i : Int, 2 ≤ i → i < N → ¬ sieve_Struck p i → P[i.toNat]?.getD 0 = 1) ∧
  (∀ i : Int, 0 ≤ i → i < N → (i < 2 ∨ sieve_Struck p i) → P[i.toNat]?.getD 0 = 0)

/-- The striking loop: also the multiples of `p` in `[p², q)`. -/
def sieve_inv3 : Inv := fun σ₀ σ =>
  let N := σ.glob.vars "n"
  let P := σ.glob.arrs "isP"
  let p := σ.loc "p"
  let q := σ.loc "q"
  N = σ₀.glob.vars "n" ∧ 2 ≤ N ∧ P.length = N.toNat ∧ 2 ≤ p ∧ p * p ≤ q ∧ p ∣ q ∧
  (∀ i : Int, 2 ≤ i → i < N → ¬ sieve_Struck p i → ¬ (p ∣ i ∧ p * p ≤ i ∧ i < q) →
    P[i.toNat]?.getD 0 = 1) ∧
  (∀ i : Int, 0 ≤ i → i < N → (i < 2 ∨ sieve_Struck p i ∨ (p ∣ i ∧ p * p ≤ i ∧ i < q)) →
    P[i.toNat]?.getD 0 = 0)

theorem sieve_vc : MainVC program [] spec [sieve_inv1, sieve_inv2, sieve_inv3] := by
  vc_gen [program, mainBody, spec, LenIs, sieve_inv1, sieve_inv2, sieve_inv3]
  vc_intros
  all_goals clear hentry
  vc_arith
  case while2.entry =>
    rcases h_2 with h | h
    · vc_arith
    · exact absurd h (sieve_not_struck_two i)
  case if1.in_bounds => have := sieve_self_lt_sq inv2_4; omega
  case store4.bounds =>
    have := Int.mul_pos (a := σw2.loc "p") (b := σw2.loc "p") (by omega) (by omega); omega
  case while3.inductive => exact Int.dvd_add inv3_6 (Int.dvd_refl _)
  case while3.inductive =>
    have hne : i ≠ σw3.loc "q" := fun he => by
      have := h_3 (he ▸ inv3_6) (he ▸ inv3_5); omega
    rw [List.getElem?_set_ne (by omega)]
    exact inv3_7 i h h_1 h_2 (fun d1 d2 => by have := h_3 d1 d2; omega)
  case while3.inductive =>
    have hpp := Int.mul_pos (a := σw2.loc "p") (b := σw2.loc "p") (by omega) (by omega)
    by_cases hiq : i = σw3.loc "q"
    · subst hiq; rw [List.getElem?_set_self (by omega)]; rfl
    · rw [List.getElem?_set_ne (by omega)]
      rcases h_2 with h2 | hs | ⟨d1, d2, d3⟩
      · exact inv3_8 i h h_1 (.inl h2)
      · exact inv3_8 i h h_1 (.inr (.inl hs))
      · refine inv3_8 i h h_1 (.inr (.inr ⟨d1, d2, ?_⟩))
        rcases Int.lt_or_le i (σw3.loc "q") with hlt | hge
        · exact hlt
        · have := Int.le_of_dvd (by omega) (Int.dvd_sub d1 inv3_6)
          omega
  case while2.inductive.if1_then =>
    exact inv3_7 i h_2 h_3 (fun hs => h_4 ((sieve_struck_succ inv3_4).mpr (.inl hs)))
      (fun d1 d2 => absurd ((sieve_struck_succ inv3_4).mpr (.inr ⟨d1, d2⟩)) h_4)
  case while2.inductive.if1_then =>
    rcases h_4 with h | h
    · exact inv3_8 i h_2 h_3 (.inl h)
    rcases (sieve_struck_succ inv3_4).mp h with hs | ⟨d1, d2⟩
    · exact inv3_8 i h_2 h_3 (.inr (.inl hs))
    · exact inv3_8 i h_2 h_3 (.inr (.inr ⟨d1, d2, by omega⟩))
  case while2.inductive.if1_else =>
    exact inv2_5 i h_2 h_3 (fun hs => h_4 ((sieve_struck_succ inv2_4).mpr (.inl hs)))
  case while2.inductive.if1_else =>
    rcases h_4 with h | h
    · exact inv2_6 i h_2 h_3 (.inl h)
    rcases (sieve_struck_succ inv2_4).mp h with hs | ⟨d1, d2⟩
    · exact inv2_6 i h_2 h_3 (.inr hs)
    · have hsq := sieve_self_lt_sq inv2_4
      have hself : sieve_Struck (σw2.loc "p") (σw2.loc "p") := by
        by_cases hs : sieve_Struck (σw2.loc "p") (σw2.loc "p")
        · exact hs
        · exact absurd (inv2_5 _ inv2_4 (by omega) hs) cond1
      exact inv2_6 i h_2 h_3 (.inr (sieve_struck_of_struck_self inv2_4 hself d1 d2))
  case post =>
    have key : ∀ x : Int, 0 ≤ x → x < σ₀.glob.vars "n" →
        ((σw2.glob.arrs "isP")[x.toNat]?.getD 0 = 1 ↔ Prime x) := by
      intro x hx0 hxN
      constructor
      · intro h1
        rcases Int.lt_or_le x 2 with hlt | h2
        · exact absurd (inv2_6 x hx0 hxN (.inl hlt)) (by omega)
        · by_cases hs : sieve_Struck (σw2.loc "p") x
          · exact absurd (inv2_6 x hx0 hxN (.inr hs)) (by omega)
          · exact sieve_prime_of_not_struck h2 (by omega) (by omega) hs
      · intro hpr
        exact inv2_5 x hpr.1 hxN (sieve_not_struck_of_prime hpr)
    simpa using key (i : Int) (by omega) (by omega)

theorem sieve_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.Sieve.spec LHL.Bench.Textbook.Sieve.program :=
  .of_main sieve_vc
