import LHL.Opsem.Scope
import LHL.Bench.Textbook.BucketizeB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def bucketizeBCex : State := ⟨⟨upd (upd (fun _ => 0) "n" 1) "b" 1, upd (upd (fun _ => []) "a" [0]) "c" [0]⟩, fun _ => 0⟩

theorem bucketizeB_entry : IsEntryState LHL.Bench.Textbook.BucketizeB.program bucketizeBCex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  by_cases hc : ga = "c"
  · subst hc; rfl
  simp [LHL.Bench.Textbook.BucketizeB.program, findSize, upd, ha, Ne.symm ha, hc, Ne.symm hc]

theorem bucketizeB_not_ok : ¬ Holds LHL.Bench.Textbook.BucketizeB.spec LHL.Bench.Textbook.BucketizeB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 40) (hs := []) (σ₀ := bucketizeBCex) (bad := (fun _ => false))
    rfl bucketizeB_entry (by simp [LHL.Bench.Textbook.BucketizeB.spec, LHL.Bench.Textbook.BucketizeB.LenIs, bucketizeBCex, State.gv, State.arr, upd] <;> decide)
    (fun _ h => nomatch h) (by decide)
-- !task @end

end LHL.Task
