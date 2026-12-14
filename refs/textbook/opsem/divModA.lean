import LHL.Opsem.Scope
import LHL.Bench.Textbook.DivModA

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def divModACex : State := ⟨⟨upd (upd (fun _ => 0) "x" 1) "y" 1, fun _ => []⟩, fun _ => 0⟩

theorem divModA_entry : IsEntryState LHL.Bench.Textbook.DivModA.program divModACex := by
  exact ⟨_, _, rfl, fun _ => rfl⟩

theorem divModA_not_ok : ¬ Holds LHL.Bench.Textbook.DivModA.spec LHL.Bench.Textbook.DivModA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 20) (hs := []) (σ₀ := divModACex) (bad := (fun e => decide (e.state.loc "r" = 1)))
    rfl divModA_entry (by simp [LHL.Bench.Textbook.DivModA.spec, divModACex, State.gv, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.DivModA.spec] at hpost
    simp [State.lv, State.gv, divModACex, upd] at hb hpost; omega) (by decide)
-- !task @end

end LHL.Task
