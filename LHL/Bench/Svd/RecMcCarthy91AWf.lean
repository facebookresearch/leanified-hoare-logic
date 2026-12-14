/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecMcCarthy91A` (generated; do not edit). -/
import LHL.Bench.Svd.RecMcCarthy91A
import LHL.WfCheck

namespace LHL.Bench.Svd.RecMcCarthy91A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecMcCarthy91A
