import LHL.Opsem.Scope
import LHL.Bench.Textbook.GaussSumB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def gaussSumBCex : State := ⟨⟨upd (fun _ => 0) "n" 1, fun _ => []⟩, fun _ => 0⟩

theorem gaussSumB_entry : IsEntryState LHL.Bench.Textbook.GaussSumB.program gaussSumBCex := by
  exact ⟨_, _, rfl, fun _ => rfl⟩

theorem gaussSumB_not_ok : ¬ Holds LHL.Bench.Textbook.GaussSumB.spec LHL.Bench.Textbook.GaussSumB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 20) (hs := []) (σ₀ := gaussSumBCex) (bad := (fun e => decide (e.state.loc "s" = 0)))
    rfl gaussSumB_entry (by simp [LHL.Bench.Textbook.GaussSumB.spec, gaussSumBCex, State.gv, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.GaussSumB.spec] at hpost
    simp [State.lv, State.gv, gaussSumBCex, upd] at hb hpost; omega) (by decide)
-- !task @end

end LHL.Task
