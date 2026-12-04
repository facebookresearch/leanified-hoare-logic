/- Well-formedness of the memsafe program `memsafe_8180` (generated; do not edit). -/
import LHL.Bench.Memsafe.T8180
import LHL.WfCheck

namespace LHL.Bench.Memsafe.T8180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem program_wf : WfProgram program := by decide

end LHL.Bench.Memsafe.T8180
