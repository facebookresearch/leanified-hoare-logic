open LHL.Vcgen LHL.Bench.Textbook.DigitSum

/-- The loop invariant: `s + digits(v) = digits(n)`, `0 ≤ v`. -/
def digitSum_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "v" ∧
  σ.loc "s" + Int.ofNat (digitsSum (σ.loc "v").toNat) = Int.ofNat (digitsSum (σ₀.glob.vars "n").toNat)

theorem digitSum_step (v : Int) (h : 0 < v) :
    ((digitsSum v.toNat : Nat) : Int) = v % 10 + ((digitsSum (v / 10).toNat : Nat) : Int) := by
  obtain ⟨m, hm⟩ : ∃ m : Nat, v.toNat = m + 1 := ⟨v.toNat - 1, by omega⟩
  have h1 : (v / 10).toNat = (m + 1) / 10 := by omega
  have h2 : v % 10 = (((m + 1) % 10 : Nat) : Int) := by omega
  rw [hm, h1, h2, digitsSum]
  simp

theorem digitSum_vc : MainVC program [] spec [digitSum_inv] := by
  vc_gen [program, mainBody, spec, digitSum_inv]
  vc_intros
  vc_arith
  case while1.inductive =>
    rw [← inv1_3, digitSum_step _ guard1]; omega
  case post =>
    have : σw1.loc "v" = 0 := by omega
    rw [← inv1_3, this]; simp [digitsSum]

theorem digitSum_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.DigitSum.spec LHL.Bench.Textbook.DigitSum.program :=
  .of_main digitSum_vc
