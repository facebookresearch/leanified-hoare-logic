/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecFibo2calls10B` (generated; do not edit). -/
import LHL.Bench.Svd.RecFibo2calls10B
import LHL.WfCheck

namespace LHL.Bench.Svd.RecFibo2calls10B

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecFibo2calls10B
