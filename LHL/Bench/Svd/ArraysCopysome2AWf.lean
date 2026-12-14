/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysCopysome2A` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysCopysome2A
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysCopysome2A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysCopysome2A
