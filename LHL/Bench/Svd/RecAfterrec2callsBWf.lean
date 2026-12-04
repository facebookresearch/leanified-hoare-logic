/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecAfterrec2callsB` (generated; do not edit). -/
import LHL.Bench.Svd.RecAfterrec2callsB
import LHL.WfCheck

namespace LHL.Bench.Svd.RecAfterrec2callsB

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecAfterrec2callsB
