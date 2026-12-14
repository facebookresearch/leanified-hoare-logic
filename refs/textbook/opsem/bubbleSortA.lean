import LHL.Opsem.Scope
import LHL.Bench.Textbook.BubbleSortA

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def bubbleSortACex : State := ⟨⟨upd (fun _ => 0) "n" 2, upd (fun _ => []) "a" [1, 0]⟩, fun _ => 0⟩

theorem bubbleSortA_entry : IsEntryState LHL.Bench.Textbook.BubbleSortA.program bubbleSortACex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.BubbleSortA.program, findSize, upd, ha, Ne.symm ha]

theorem bubbleSortA_not_ok : ¬ Holds LHL.Bench.Textbook.BubbleSortA.spec LHL.Bench.Textbook.BubbleSortA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 60) (hs := []) (σ₀ := bubbleSortACex) (bad := (fun e => decide (e.state.glob.arrs "a" = [1, 0])))
    rfl bubbleSortA_entry (by simp [LHL.Bench.Textbook.BubbleSortA.spec, LHL.Bench.Textbook.BubbleSortA.LenIs, bubbleSortACex, State.gv, State.arr, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.BubbleSortA.spec] at hpost
    simp [State.arr, LHL.Bench.Textbook.BubbleSortA.Sorted] at hb hpost; simp [hb] at hpost) (by decide)
-- !task @end

end LHL.Task
