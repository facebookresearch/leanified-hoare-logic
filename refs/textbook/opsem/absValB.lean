import LHL.Opsem.Scope
import LHL.Bench.Textbook.AbsValB

namespace LHL.Task
open LHL

-- !task @start

theorem absValB_not_ok : ¬ Holds LHL.Bench.Textbook.AbsValB.spec LHL.Bench.Textbook.AbsValB.program :=
  LHL.Interp.not_holds_of_runRefutes (n := 10) (hs := []) (σ₀ := ⟨⟨fun _ => -1, fun _ => []⟩, fun _ => 0⟩)
    (bad := fun e => decide (e.state.loc "r" < 0)) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial
    (fun e hb hpost => by simp at hb; exact absurd hpost.1 (by simp [State.lv]; omega)) (by decide)
-- !task @end

end LHL.Task
