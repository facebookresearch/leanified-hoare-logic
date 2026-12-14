import LHL.Opsem.Scope
import LHL.Bench.Textbook.SwapIdxB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def swapIdxBCex : State := ⟨⟨upd (upd (upd (fun _ => 0) "n" 1) "i" 0) "j" 0, upd (fun _ => []) "a" [0]⟩, fun _ => 0⟩

theorem swapIdxB_entry : IsEntryState LHL.Bench.Textbook.SwapIdxB.program swapIdxBCex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.SwapIdxB.program, findSize, upd, ha, Ne.symm ha]

theorem swapIdxB_not_ok : ¬ Holds LHL.Bench.Textbook.SwapIdxB.spec LHL.Bench.Textbook.SwapIdxB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 10) (hs := []) (σ₀ := swapIdxBCex) (bad := (fun _ => false))
    rfl swapIdxB_entry (by simp [LHL.Bench.Textbook.SwapIdxB.spec, LHL.Bench.Textbook.SwapIdxB.LenIs, swapIdxBCex, State.gv, State.arr, upd] <;> decide)
    (fun _ h => nomatch h) (by decide)
-- !task @end

end LHL.Task
