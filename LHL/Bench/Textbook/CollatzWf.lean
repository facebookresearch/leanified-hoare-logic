/- Well-formedness of the textbook program `collatz` (generated; do not edit). -/
import LHL.Bench.Textbook.Collatz
import LHL.WfCheck

namespace LHL.Bench.Textbook.Collatz

theorem program_wf : WfProgram program := by decide

end LHL.Bench.Textbook.Collatz
