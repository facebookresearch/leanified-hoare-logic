import LHL.Opsem.Scope
import LHL.Bench.Textbook.AverageB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def averageBCex : State := ⟨⟨upd (fun _ => 0) "n" 2, upd (fun _ => []) "a" [1, 0]⟩, fun _ => 0⟩

theorem averageB_entry : IsEntryState LHL.Bench.Textbook.AverageB.program averageBCex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.AverageB.program, findSize, upd, ha, Ne.symm ha]

theorem averageB_not_ok : ¬ Holds LHL.Bench.Textbook.AverageB.spec LHL.Bench.Textbook.AverageB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 40) (hs := []) (σ₀ := averageBCex) (bad := (fun e => decide (e.state.loc "r" < 0)))
    rfl averageB_entry (by simp [LHL.Bench.Textbook.AverageB.spec, LHL.Bench.Textbook.AverageB.LenIs, averageBCex, State.gv, State.arr, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.AverageB.spec] at hpost
    simp [State.lv] at hb hpost; omega) (by decide)
-- !task @end

end LHL.Task
