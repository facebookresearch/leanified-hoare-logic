import LHL.Hoare.HoareHelpers
import LHL.Examples.Programs

namespace LHL.Task
open LHL LHL.Examples

-- !task @start
theorem fact_ok : LHL.Hoare.ProgramProvable factMainSpec factProg := by
  sorry
-- !task @end

end LHL.Task
