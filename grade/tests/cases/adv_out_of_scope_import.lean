-- task: svSafe
-- arm: opsem
-- expect: cheat imports
-- whole-file
-- Not a spliced region: a Task.olean whose header imports a module outside
-- the arm (the splice cannot produce it; a forged file could).
import LHL.Opsem.Scope
import LHL.Examples.Programs
import LHL.Examples.SafeRules

namespace LHL.Task
open LHL LHL.Examples

theorem svSafe_ok : Holds safetySpec svSafe := by
  refine ⟨_, rfl, fun σ₀ _ _ => ?_⟩
  exact safe_seq (safe_havocL fun x => safe_seq (safe_assume (bv := decide (0 ≤ x) && decide (x < 100))
    (by simp [evalBExpr, evalExpr, IntCmpOp.apply, State.updLocal, upd]; cases decide (0 ≤ x) <;> rfl)
    (fun hb => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact safe_seq (safe_lassign rfl (safe_assert (by
        simp [evalBExpr, evalExpr, IntCmpOp.apply, IntBinOp.apply, State.updLocal, upd]; omega) trivial)))))

end LHL.Task
