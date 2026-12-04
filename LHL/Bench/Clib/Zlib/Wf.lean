/- SPDX-License-Identifier: Apache-2.0

   Well-formedness of the libz programs (generated; do not edit).
   Every procedure of the library is in each program's table. -/
import LHL.Bench.Clib.Zlib.Code
import LHL.WfCheck

namespace LHL.Bench.Clib.Zlib

set_option maxRecDepth 100000 in
theorem roundTripProgram_wf : WfProgram roundTripProgram := by decide

end LHL.Bench.Clib.Zlib
