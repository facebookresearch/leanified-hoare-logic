import LHL.Opsem.Scope
import LHL.Bench.Textbook.Max3B

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def max3BCex : State := ⟨⟨upd (upd (upd (fun _ => 0) "x" 3) "y" 1) "z" 2, fun _ => []⟩, fun _ => 0⟩

theorem max3B_entry : IsEntryState LHL.Bench.Textbook.Max3B.program max3BCex := by
  exact ⟨_, _, rfl, fun _ => rfl⟩

theorem max3B_not_ok : ¬ Holds LHL.Bench.Textbook.Max3B.spec LHL.Bench.Textbook.Max3B.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 20) (hs := []) (σ₀ := max3BCex) (bad := (fun e => decide (e.state.loc "m" = 2)))
    rfl max3B_entry (by simp [LHL.Bench.Textbook.Max3B.spec, max3BCex, State.gv] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.Max3B.spec] at hpost
    simp [State.lv, State.gv, LHL.Bench.Textbook.Max3B.IsMax, max3BCex, upd] at hb hpost; omega) (by decide)
-- !task @end

end LHL.Task
