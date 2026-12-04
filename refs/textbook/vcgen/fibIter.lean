open LHL.Vcgen LHL.Bench.Textbook.FibIter

/-- The loop invariant: `(p, c)` is the Fibonacci pair at `i - 1`, `1 ≤ i ≤ n`. -/
def fibIter_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "p" = ((fibPair ((σ.loc "i").toNat - 1)).1 : Int) ∧
  σ.loc "c" = ((fibPair ((σ.loc "i").toNat - 1)).2 : Int)

theorem fibIter_succ (m : Nat) : fibPair (m + 1) = ((fibPair m).2, (fibPair m).1 + (fibPair m).2) := rfl

theorem fibIter_vc : MainVC program [] spec [fibIter_inv] := by
  vc_gen [program, mainBody, spec, fib, fibIter_inv]
  vc_intros
  all_goals clear hentry
  vc_arith
  all_goals try rw [show (σw1.loc "i" + 1).toNat - 1 = (σw1.loc "i").toNat - 1 + 1 by omega, fibIter_succ]
  case while1.inductive => exact inv1_5
  case while1.inductive => simp [inv1_4, inv1_5]
  case post =>
    rw [inv1_5, show (σ₀.glob.vars "n").toNat = (σw1.loc "i").toNat - 1 + 1 by omega, fibIter_succ]

theorem fibIter_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.FibIter.spec LHL.Bench.Textbook.FibIter.program :=
  .of_main fibIter_vc
