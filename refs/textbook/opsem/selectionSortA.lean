import LHL.Opsem.Scope
import LHL.Bench.Textbook.SelectionSortA

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def selectionSortACex : State := ⟨⟨upd (fun _ => 0) "n" 1, upd (fun _ => []) "a" [0]⟩, fun _ => 0⟩

theorem selectionSortA_entry : IsEntryState LHL.Bench.Textbook.SelectionSortA.program selectionSortACex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.SelectionSortA.program, findSize, upd, ha, Ne.symm ha]

theorem selectionSortA_not_ok : ¬ Holds LHL.Bench.Textbook.SelectionSortA.spec LHL.Bench.Textbook.SelectionSortA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 30) (hs := []) (σ₀ := selectionSortACex) (bad := (fun _ => false))
    rfl selectionSortA_entry (by simp [LHL.Bench.Textbook.SelectionSortA.spec, LHL.Bench.Textbook.SelectionSortA.LenIs, selectionSortACex, State.gv, State.arr, upd] <;> decide)
    (fun _ h => nomatch h) (by decide)
-- !task @end

end LHL.Task
