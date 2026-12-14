import LHL.Opsem.Scope
import LHL.Bench.Textbook.MatElemB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def matElemBCex : State := ⟨⟨upd (upd (upd (upd (fun _ => 0) "r" 1) "c" 2) "i" 0) "j" 1, upd (fun _ => []) "a" [0, 0]⟩, fun _ => 0⟩

theorem matElemB_entry : IsEntryState LHL.Bench.Textbook.MatElemB.program matElemBCex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.MatElemB.program, findSize, upd, ha, Ne.symm ha]

theorem matElemB_not_ok : ¬ Holds LHL.Bench.Textbook.MatElemB.spec LHL.Bench.Textbook.MatElemB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 10) (hs := []) (σ₀ := matElemBCex) (bad := (fun _ => false))
    rfl matElemB_entry (by simp [LHL.Bench.Textbook.MatElemB.spec, matElemBCex, State.gv, State.arr, upd] <;> decide)
    (fun _ h => nomatch h) (by decide)
-- !task @end

end LHL.Task
