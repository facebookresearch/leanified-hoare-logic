open LHL.Vcgen LHL.Bench.Textbook.PowFastB

/-- The loop invariant: `r · bb^ee = b^e`, `0 ≤ ee`. -/
def powFastB_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "ee" ∧
  σ.loc "r" * σ.loc "bb" ^ (σ.loc "ee").toNat = σ₀.glob.vars "b" ^ (σ₀.glob.vars "e").toNat

theorem powFastB_sq (x : Int) (k : Nat) : (x * x) ^ k = x ^ (2 * k) := by
  rw [Int.mul_pow, ← Int.pow_add]; congr 1; omega

theorem powFastB_odd (x e : Int) (h : e % 2 = 1) (h0 : 0 ≤ e) :
    x ^ e.toNat = x * (x * x) ^ (e / 2).toNat := by
  rw [powFastB_sq, show e.toNat = 2 * (e / 2).toNat + 1 by omega, Int.pow_succ, Int.mul_comm]

theorem powFastB_even (x e : Int) (h : ¬ e % 2 = 1) (h0 : 0 ≤ e) :
    x ^ e.toNat = (x * x) ^ (e / 2).toNat := by
  rw [powFastB_sq, show e.toNat = 2 * (e / 2).toNat by omega]

theorem powFastB_vc : MainVC program [] spec [powFastB_inv] := by
  vc_gen [program, mainBody, spec, powFastB_inv]
  vc_intros
  vc_arith
  case while1.inductive.if1_then => rw [← inv1_3, powFastB_odd _ _ cond1 inv1_2, Int.mul_assoc]
  case while1.inductive.if1_else => rw [← inv1_3, powFastB_even _ _ cond1 inv1_2]
  case post => rw [← inv1_3, show (σw1.loc "ee").toNat = 0 by omega, Int.pow_zero, Int.mul_one]

theorem powFastB_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.PowFastB.spec LHL.Bench.Textbook.PowFastB.program :=
  .of_main powFastB_vc
