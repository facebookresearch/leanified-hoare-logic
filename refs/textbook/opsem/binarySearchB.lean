import LHL.Opsem.Scope
import LHL.Bench.Textbook.BinarySearchB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def binarySearchBCex : State := ⟨⟨upd (upd (fun _ => 0) "n" 2) "key" 1, upd (fun _ => []) "a" [0, 1]⟩, fun _ => 0⟩

theorem binarySearchB_entry : IsEntryState LHL.Bench.Textbook.BinarySearchB.program binarySearchBCex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.BinarySearchB.program, findSize, upd, ha, Ne.symm ha]

theorem binarySearchB_not_ok : ¬ Holds LHL.Bench.Textbook.BinarySearchB.spec LHL.Bench.Textbook.BinarySearchB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 40) (hs := []) (σ₀ := binarySearchBCex) (bad := (fun e => decide (e.state.loc "idx" < 0)))
    rfl binarySearchB_entry (by simp [LHL.Bench.Textbook.BinarySearchB.spec, LHL.Bench.Textbook.BinarySearchB.Sorted, LHL.Bench.Textbook.BinarySearchB.LenIs, binarySearchBCex, State.gv, State.arr, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.BinarySearchB.spec] at hpost
    simp [State.lv, State.arr, State.gv, binarySearchBCex, upd] at hb hpost; omega) (by decide)
-- !task @end

end LHL.Task
