/- Well-formedness of the textbook program `quickSortRec`. -/
import LHL.Bench.Textbook.QuickSortRec
import LHL.WfCheck

namespace LHL.Bench.Textbook.QuickSortRec

theorem program_wf : WfProgram program := by decide

end LHL.Bench.Textbook.QuickSortRec
