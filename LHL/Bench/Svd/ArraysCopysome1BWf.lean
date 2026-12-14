/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysCopysome1B` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysCopysome1B
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysCopysome1B

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysCopysome1B
