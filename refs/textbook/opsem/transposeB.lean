import LHL.Opsem.Scope
import LHL.Bench.Textbook.TransposeB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def transposeBCex : State := ⟨⟨upd (upd (fun _ => 0) "r" 1) "c" 2, upd (upd (fun _ => []) "a" [0, 0]) "b" [0, 0]⟩, fun _ => 0⟩

theorem transposeB_entry : IsEntryState LHL.Bench.Textbook.TransposeB.program transposeBCex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  by_cases hb : ga = "b"
  · subst hb; rfl
  simp [LHL.Bench.Textbook.TransposeB.program, findSize, upd, ha, Ne.symm ha, hb, Ne.symm hb]

theorem transposeB_not_ok : ¬ Holds LHL.Bench.Textbook.TransposeB.spec LHL.Bench.Textbook.TransposeB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 40) (hs := []) (σ₀ := transposeBCex) (bad := (fun _ => false))
    rfl transposeB_entry (by simp [LHL.Bench.Textbook.TransposeB.spec, transposeBCex, State.gv, State.arr, upd] <;> decide)
    (fun _ h => nomatch h) (by decide)
-- !task @end

end LHL.Task
