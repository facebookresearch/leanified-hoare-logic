/- Well-formedness of the textbook program `sieve` (generated; do not edit). -/
import LHL.Bench.Textbook.Sieve
import LHL.WfCheck

namespace LHL.Bench.Textbook.Sieve

theorem program_wf : WfProgram program := by decide

end LHL.Bench.Textbook.Sieve
