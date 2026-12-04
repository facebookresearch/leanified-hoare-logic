open LHL.Vcgen LHL.Bench.Textbook.Factorial

/-- The loop invariant: `f = (i - 1)!`, `1 ≤ i ≤ n + 1`. -/
def factorial_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" + 1 ∧
  σ.loc "f" = Int.ofNat (fact ((σ.loc "i").toNat - 1))

theorem factorial_fact_succ (i : Int) (h : 1 ≤ i) :
    ((fact (i.toNat - 1) : Nat) : Int) * i = ((fact i.toNat : Nat) : Int) := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, i = (m + 1 : Nat) := ⟨(i - 1).toNat, by omega⟩
  simp only [Int.toNat_natCast, Nat.add_sub_cancel, fact]
  simp [Int.mul_comm]

theorem factorial_vc : MainVC program [] spec [factorial_inv] := by
  vc_gen [program, mainBody, spec, factorial_inv]
  vc_intros
  vc_arith
  case while1.inductive =>
    rw [inv1_4, factorial_fact_succ _ inv1_2, show (σw1.loc "i" + 1).toNat - 1 = (σw1.loc "i").toNat by omega]

theorem factorial_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.Factorial.spec LHL.Bench.Textbook.Factorial.program :=
  .of_main factorial_vc
