import LHL.Opsem.Scope
import LHL.Bench.Textbook.KadaneB

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def kadaneBCex : State := ⟨⟨upd (fun _ => 0) "n" 1, upd (fun _ => []) "a" [(-1)]⟩, fun _ => 0⟩

theorem kadaneB_entry : IsEntryState LHL.Bench.Textbook.KadaneB.program kadaneBCex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.KadaneB.program, findSize, upd, ha, Ne.symm ha]

theorem kadaneB_not_ok : ¬ Holds LHL.Bench.Textbook.KadaneB.spec LHL.Bench.Textbook.KadaneB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 40) (hs := []) (σ₀ := kadaneBCex) (bad := (fun e => decide (e.state.loc "best" = 0)))
    rfl kadaneB_entry (by simp [LHL.Bench.Textbook.KadaneB.spec, LHL.Bench.Textbook.KadaneB.LenIs, kadaneBCex, State.gv, State.arr, upd] <;> decide)
    (fun e hb hpost => by
    simp only [LHL.Bench.Textbook.KadaneB.spec] at hpost
    obtain ⟨⟨i, l, hl, hil, hs⟩, -⟩ := hpost.1
    simp [State.lv, State.arr, kadaneBCex, upd] at hb hil hs
    have hi : i = 0 := by omega
    have hl1 : l = 1 := by omega
    subst hi hl1; simp [hb] at hs) (by decide)
-- !task @end

end LHL.Task
