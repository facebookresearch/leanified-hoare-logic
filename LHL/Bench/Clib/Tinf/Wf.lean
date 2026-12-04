/- SPDX-License-Identifier: Apache-2.0

   Well-formedness of the tinf programs (generated; do not edit).
   Every procedure of the library is in each program's table. -/
import LHL.Bench.Clib.Tinf.Code
import LHL.WfCheck

namespace LHL.Bench.Clib.Tinf

set_option maxRecDepth 100000 in
theorem zlibUncompressProgram_wf : WfProgram zlibUncompressProgram := by decide

end LHL.Bench.Clib.Tinf
