/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsPhases2B` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsPhases2B
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsPhases2B

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsPhases2B
