import LHL.WP.WPHelpers
import LHL.Bench.Textbook.Horner3

namespace LHL.Task
open LHL

-- !task @start
open LHL.WP in
theorem horner3_ok : LHL.WP.ProgramProvable LHL.Bench.Textbook.Horner3.spec LHL.Bench.Textbook.Horner3.program := by
  refine programProvable_of_noSpecs ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  wp_step
  wp_eval [LHL.Bench.Textbook.Horner3.spec]
  simp only [Int.add_mul, Int.mul_assoc]
-- !task @end

end LHL.Task
