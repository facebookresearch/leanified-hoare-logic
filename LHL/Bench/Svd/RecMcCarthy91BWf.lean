/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecMcCarthy91B` (generated; do not edit). -/
import LHL.Bench.Svd.RecMcCarthy91B
import LHL.WfCheck

namespace LHL.Bench.Svd.RecMcCarthy91B

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecMcCarthy91B
