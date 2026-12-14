import LHL.Opsem.Scope
import LHL.Bench.Textbook.InsertionSortA

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def insertionSortACex : State := ⟨⟨upd (fun _ => 0) "n" 2, upd (fun _ => []) "a" [1, 0]⟩, fun _ => 0⟩

theorem insertionSortA_entry : IsEntryState LHL.Bench.Textbook.InsertionSortA.program insertionSortACex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.InsertionSortA.program, findSize, upd, ha, Ne.symm ha]

theorem insertionSortA_not_ok : ¬ Holds LHL.Bench.Textbook.InsertionSortA.spec LHL.Bench.Textbook.InsertionSortA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 80) (hs := []) (σ₀ := insertionSortACex) (bad := (fun e => decide (e.state.glob.arrs "a" = [1, 1])))
    rfl insertionSortA_entry (by simp [LHL.Bench.Textbook.InsertionSortA.spec, LHL.Bench.Textbook.InsertionSortA.LenIs, insertionSortACex, State.gv, State.arr, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.InsertionSortA.spec] at hpost
    simp [State.arr, insertionSortACex, upd] at hb hpost; rw [hb] at hpost; exact absurd hpost.2 (by decide)) (by decide)
-- !task @end

end LHL.Task
