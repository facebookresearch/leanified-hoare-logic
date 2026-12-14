import LHL.Opsem.Scope
import LHL.Bench.Textbook.DivSafeB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def divSafeBCex : State := ⟨⟨upd (upd (fun _ => 0) "x" 0) "y" 0, fun _ => []⟩, fun _ => 0⟩

theorem divSafeB_entry : IsEntryState LHL.Bench.Textbook.DivSafeB.program divSafeBCex := by
  exact ⟨_, _, rfl, fun _ => rfl⟩

theorem divSafeB_not_ok : ¬ Holds LHL.Bench.Textbook.DivSafeB.spec LHL.Bench.Textbook.DivSafeB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 10) (hs := []) (σ₀ := divSafeBCex) (bad := (fun _ => false))
    rfl divSafeB_entry (by simp [LHL.Bench.Textbook.DivSafeB.spec, divSafeBCex, State.gv] <;> decide)
    (fun _ h => nomatch h) (by decide)
-- !task @end

end LHL.Task
