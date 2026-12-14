open LHL.Vcgen LHL.Bench.Textbook.ExtGcd

theorem extGcd_bezout (sa ta sb tb q x y : Int) :
    (sa - q * sb) * x + (ta - q * tb) * y = (sa * x + ta * y) - q * (sb * x + tb * y) := by
  rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  omega

theorem extGcd_dvd_step (a b q d : Int) : (d ∣ b ∧ d ∣ a - q * b) ↔ (d ∣ a ∧ d ∣ b) := by
  constructor
  · rintro ⟨hb, hr⟩
    refine ⟨?_, hb⟩
    have := Int.dvd_add hr (Int.dvd_trans hb (Int.dvd_mul_left q b))
    rwa [Int.sub_add_cancel] at this
  · rintro ⟨ha, hb⟩
    exact ⟨hb, Int.dvd_sub ha (Int.dvd_trans hb (Int.dvd_mul_left q b))⟩

/-- The loop invariant: globals unchanged, `1 ≤ a`, `0 ≤ b`, Bézout's identities for
    `a` and `b`, and `(a, b)` has the common divisors of `(x, y)`. -/
def extGcd_inv : Inv := fun σ₀ σ =>
  let x := σ₀.glob.vars "x"
  let y := σ₀.glob.vars "y"
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "a" ∧ 0 ≤ σ.loc "b" ∧
  σ.loc "sa" * x + σ.loc "ta" * y = σ.loc "a" ∧
  σ.loc "sb" * x + σ.loc "tb" * y = σ.loc "b" ∧
  ∀ d : Int, (d ∣ σ.loc "a" ∧ d ∣ σ.loc "b") ↔ (d ∣ x ∧ d ∣ y)

theorem extGcd_vc : MainVC program [] spec [extGcd_inv] := by
  vc_gen [program, mainBody, spec, IsGcd, extGcd_inv]
  vc_intros
  all_goals clear hentry
  vc_arith
  case while1.inductive =>
    have h1 := Int.emod_nonneg (σw1.loc "a") guard1
    rw [Int.emod_def, Int.mul_comm] at h1
    omega
  case while1.inductive => rw [extGcd_dvd_step]; exact inv1_6 d
  case post => exact ((inv1_6 _).1 ⟨Int.dvd_refl _, by rw [guard1]; exact Int.dvd_zero _⟩).1
  case post => exact ((inv1_6 _).1 ⟨Int.dvd_refl _, by rw [guard1]; exact Int.dvd_zero _⟩).2
  case post => exact Int.le_of_dvd (by omega) ((inv1_6 d).2 ⟨h, h_1⟩).1

theorem extGcd_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.ExtGcd.spec LHL.Bench.Textbook.ExtGcd.program :=
  .of_main extGcd_vc
