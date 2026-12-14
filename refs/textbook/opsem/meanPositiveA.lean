import LHL.Opsem.Scope
import LHL.Bench.Textbook.MeanPositiveA

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def meanPositiveACex : State := ⟨⟨upd (fun _ => 0) "n" 1, upd (fun _ => []) "a" [1]⟩, fun _ => 0⟩

theorem meanPositiveA_entry : IsEntryState LHL.Bench.Textbook.MeanPositiveA.program meanPositiveACex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.MeanPositiveA.program, findSize, upd, ha, Ne.symm ha]

theorem meanPositiveA_not_ok : ¬ Holds LHL.Bench.Textbook.MeanPositiveA.spec LHL.Bench.Textbook.MeanPositiveA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 40) (hs := []) (σ₀ := meanPositiveACex) (bad := (fun _ => false))
    rfl meanPositiveA_entry (by simp [LHL.Bench.Textbook.MeanPositiveA.spec, LHL.Bench.Textbook.MeanPositiveA.LenIs, meanPositiveACex, State.gv, State.arr, upd] <;> decide)
    (fun _ h => nomatch h) (by decide)
-- !task @end

end LHL.Task
