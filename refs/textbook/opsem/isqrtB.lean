import LHL.Opsem.Scope
import LHL.Bench.Textbook.IsqrtB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def isqrtBCex : State := ⟨⟨upd (fun _ => 0) "n" 1, fun _ => []⟩, fun _ => 0⟩

theorem isqrtB_entry : IsEntryState LHL.Bench.Textbook.IsqrtB.program isqrtBCex := by
  exact ⟨_, _, rfl, fun _ => rfl⟩

theorem isqrtB_not_ok : ¬ Holds LHL.Bench.Textbook.IsqrtB.spec LHL.Bench.Textbook.IsqrtB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 20) (hs := []) (σ₀ := isqrtBCex) (bad := (fun e => decide (e.state.loc "r" = 0)))
    rfl isqrtB_entry (by simp [LHL.Bench.Textbook.IsqrtB.spec, isqrtBCex, State.gv, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.IsqrtB.spec] at hpost
    simp at hb; simp [State.lv, State.gv, isqrtBCex, upd, hb] at hpost) (by decide)
-- !task @end

end LHL.Task
