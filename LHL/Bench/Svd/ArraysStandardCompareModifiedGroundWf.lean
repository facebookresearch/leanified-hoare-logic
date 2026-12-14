/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysStandardCompareModifiedGround` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysStandardCompareModifiedGround
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysStandardCompareModifiedGround

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysStandardCompareModifiedGround
