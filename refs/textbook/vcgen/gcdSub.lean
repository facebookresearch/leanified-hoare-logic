open LHL.Vcgen LHL.Bench.Textbook.GcdSub

/-- The loop invariant: `a, b ≥ 1` have the same common divisors as `x, y`. -/
def gcdSub_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "a" ∧ 1 ≤ σ.loc "b" ∧
  ∀ d : Int, (d ∣ σ.loc "a" ∧ d ∣ σ.loc "b") ↔ (d ∣ σ₀.glob.vars "x" ∧ d ∣ σ₀.glob.vars "y")

theorem gcdSub_sub_left (a b : Int) (d : Int) : (d ∣ a - b ∧ d ∣ b) ↔ (d ∣ a ∧ d ∣ b) :=
  ⟨fun ⟨h1, h2⟩ => ⟨by simpa using Int.dvd_add h1 h2, h2⟩, fun ⟨h1, h2⟩ => ⟨Int.dvd_sub h1 h2, h2⟩⟩

theorem gcdSub_sub_right (a b : Int) (d : Int) : (d ∣ a ∧ d ∣ b - a) ↔ (d ∣ a ∧ d ∣ b) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, by simpa using Int.dvd_add h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, Int.dvd_sub h2 h1⟩⟩

theorem gcdSub_vc : MainVC program [] spec [gcdSub_inv] := by
  vc_gen [program, mainBody, spec, IsGcd, gcdSub_inv]
  vc_intros
  vc_arith
  case while1.inductive.if1_then => rw [gcdSub_sub_left]; exact inv1_4 d
  case while1.inductive.if1_else => rw [gcdSub_sub_right]; exact inv1_4 d
  case post => exact ((inv1_4 _).mp ⟨Int.dvd_refl _, guard1 ▸ Int.dvd_refl _⟩).1
  case post => exact ((inv1_4 _).mp ⟨Int.dvd_refl _, guard1 ▸ Int.dvd_refl _⟩).2
  case post => exact Int.le_of_dvd (by omega) ((inv1_4 d).mpr ⟨h, h_1⟩).1

theorem gcdSub_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.GcdSub.spec LHL.Bench.Textbook.GcdSub.program :=
  .of_main gcdSub_vc
