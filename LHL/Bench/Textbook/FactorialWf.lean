/- Well-formedness of the textbook program `factorial` (generated; do not edit). -/
import LHL.Bench.Textbook.Factorial
import LHL.WfCheck

namespace LHL.Bench.Textbook.Factorial

theorem program_wf : WfProgram program := by decide

end LHL.Bench.Textbook.Factorial
