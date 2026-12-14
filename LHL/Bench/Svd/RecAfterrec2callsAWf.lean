/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecAfterrec2callsA` (generated; do not edit). -/
import LHL.Bench.Svd.RecAfterrec2callsA
import LHL.WfCheck

namespace LHL.Bench.Svd.RecAfterrec2callsA

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecAfterrec2callsA
