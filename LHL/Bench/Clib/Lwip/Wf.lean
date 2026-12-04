/- SPDX-License-Identifier: Apache-2.0

   Well-formedness of the lwip programs (generated; do not edit).
   Every procedure of the library is in each program's table. -/
import LHL.Bench.Clib.Lwip.Code
import LHL.WfCheck

namespace LHL.Bench.Clib.Lwip

set_option maxRecDepth 100000 in
theorem ip4Program_wf : WfProgram ip4Program := by decide

set_option maxRecDepth 100000 in
theorem ip6Program_wf : WfProgram ip6Program := by decide

end LHL.Bench.Clib.Lwip
