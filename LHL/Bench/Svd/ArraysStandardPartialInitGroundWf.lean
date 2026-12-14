/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysStandardPartialInitGround` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysStandardPartialInitGround
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysStandardPartialInitGround

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysStandardPartialInitGround
