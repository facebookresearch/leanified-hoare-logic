/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsConst1A` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsConst1A
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsConst1A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsConst1A
