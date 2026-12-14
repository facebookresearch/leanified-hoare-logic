import LHL.Opsem.Scope
import LHL.Bench.Textbook.ParityLoopB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def parityLoopBCex : State := ⟨⟨upd (fun _ => 0) "n" 1, fun _ => []⟩, fun _ => 0⟩

theorem parityLoopB_entry : IsEntryState LHL.Bench.Textbook.ParityLoopB.program parityLoopBCex := by
  exact ⟨_, _, rfl, fun _ => rfl⟩

theorem parityLoopB_not_ok : ¬ Holds LHL.Bench.Textbook.ParityLoopB.spec LHL.Bench.Textbook.ParityLoopB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 30) (hs := []) (σ₀ := parityLoopBCex) (bad := (fun e => decide (e.state.loc "e" = 0)))
    rfl parityLoopB_entry (by simp [LHL.Bench.Textbook.ParityLoopB.spec, parityLoopBCex, State.gv, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.ParityLoopB.spec] at hpost
    simp [State.lv, State.gv, parityLoopBCex, upd] at hb hpost; omega) (by decide)
-- !task @end

end LHL.Task
