/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `CfBilinearInterpolation` (generated; do not edit). -/
import LHL.Bench.Svd.CfBilinearInterpolation
import LHL.WfCheck

namespace LHL.Bench.Svd.CfBilinearInterpolation

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.CfBilinearInterpolation
