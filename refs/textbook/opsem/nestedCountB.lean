import LHL.Opsem.Scope
import LHL.Bench.Textbook.NestedCountB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def nestedCountBCex : State := ⟨⟨upd (upd (fun _ => 0) "n" 2) "m" 1, fun _ => []⟩, fun _ => 0⟩

theorem nestedCountB_entry : IsEntryState LHL.Bench.Textbook.NestedCountB.program nestedCountBCex := by
  exact ⟨_, _, rfl, fun _ => rfl⟩

theorem nestedCountB_not_ok : ¬ Holds LHL.Bench.Textbook.NestedCountB.spec LHL.Bench.Textbook.NestedCountB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 60) (hs := []) (σ₀ := nestedCountBCex) (bad := (fun e => decide (e.state.loc "c" = 1)))
    rfl nestedCountB_entry (by simp [LHL.Bench.Textbook.NestedCountB.spec, nestedCountBCex, State.gv, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.NestedCountB.spec] at hpost
    simp [State.lv, State.gv, nestedCountBCex, upd] at hb hpost; omega) (by decide)
-- !task @end

end LHL.Task
