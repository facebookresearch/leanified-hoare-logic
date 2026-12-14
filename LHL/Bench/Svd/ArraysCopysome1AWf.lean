/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysCopysome1A` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysCopysome1A
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysCopysome1A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysCopysome1A
