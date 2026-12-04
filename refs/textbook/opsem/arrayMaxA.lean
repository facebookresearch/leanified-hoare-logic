import LHL.Opsem.Scope
import LHL.Bench.Textbook.ArrayMaxA

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def arrayMaxACex : State := ⟨⟨upd (fun _ => 0) "n" 1, upd (fun _ => []) "a" [(-1)]⟩, fun _ => 0⟩

theorem arrayMaxA_entry : IsEntryState LHL.Bench.Textbook.ArrayMaxA.program arrayMaxACex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.ArrayMaxA.program, findSize, upd, ha, Ne.symm ha]

theorem arrayMaxA_not_ok : ¬ Holds LHL.Bench.Textbook.ArrayMaxA.spec LHL.Bench.Textbook.ArrayMaxA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 20) (hs := []) (σ₀ := arrayMaxACex) (bad := (fun e => decide (e.state.loc "m" = 0)))
    rfl arrayMaxA_entry (by simp [LHL.Bench.Textbook.ArrayMaxA.spec, LHL.Bench.Textbook.ArrayMaxA.LenIs, arrayMaxACex, State.gv, State.arr, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.ArrayMaxA.spec] at hpost
    simp at hb; simp [State.lv, State.arr, LHL.Bench.Textbook.ArrayMaxA.IsMax, arrayMaxACex, upd] at hpost; omega) (by decide)
-- !task @end

end LHL.Task
