/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsBinSuffix5` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsBinSuffix5
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsBinSuffix5

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsBinSuffix5
