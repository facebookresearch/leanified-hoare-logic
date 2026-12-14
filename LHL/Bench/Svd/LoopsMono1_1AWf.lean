/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsMono1_1A` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsMono1_1A
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsMono1_1A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsMono1_1A
