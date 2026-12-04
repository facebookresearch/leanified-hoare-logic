import LHL.Opsem.Scope
import LHL.Bench.Textbook.ReverseInPlaceA

namespace LHL.Task
open LHL

-- !task @start

/-- The counterexample entry state. -/
def reverseInPlaceACex : State := ⟨⟨upd (fun _ => 0) "n" 1, upd (fun _ => []) "a" [0]⟩, fun _ => 0⟩

theorem reverseInPlaceA_entry : IsEntryState LHL.Bench.Textbook.ReverseInPlaceA.program reverseInPlaceACex := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases ha : ga = "a"
  · subst ha; rfl
  simp [LHL.Bench.Textbook.ReverseInPlaceA.program, findSize, upd, ha, Ne.symm ha]

theorem reverseInPlaceA_not_ok : ¬ Holds LHL.Bench.Textbook.ReverseInPlaceA.spec LHL.Bench.Textbook.ReverseInPlaceA.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 20) (hs := []) (σ₀ := reverseInPlaceACex) (bad := (fun _ => false))
    rfl reverseInPlaceA_entry (by simp [LHL.Bench.Textbook.ReverseInPlaceA.spec, LHL.Bench.Textbook.ReverseInPlaceA.LenIs, reverseInPlaceACex, State.gv, State.arr, upd] <;> decide)
    (fun _ h => nomatch h) (by decide)
-- !task @end

end LHL.Task
