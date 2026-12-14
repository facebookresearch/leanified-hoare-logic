import LHL.Opsem.Scope
import LHL.Bench.Textbook.PowFastA

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def powFastACex : State := ⟨⟨upd (upd (fun _ => 0) "b" 2) "e" 1, fun _ => []⟩, fun _ => 0⟩

theorem powFastA_entry : IsEntryState LHL.Bench.Textbook.PowFastA.program powFastACex := by
  exact ⟨_, _, rfl, fun _ => rfl⟩

theorem powFastA_not_ok : ¬ Holds LHL.Bench.Textbook.PowFastA.spec LHL.Bench.Textbook.PowFastA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 20) (hs := []) (σ₀ := powFastACex) (bad := (fun e => decide (e.state.loc "r" = 1)))
    rfl powFastA_entry (by simp [LHL.Bench.Textbook.PowFastA.spec, powFastACex, State.gv, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.PowFastA.spec] at hpost
    simp [State.lv, State.gv, powFastACex, upd] at hb hpost; omega) (by decide)
-- !task @end

end LHL.Task
