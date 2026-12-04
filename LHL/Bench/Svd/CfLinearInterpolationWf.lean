/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `CfLinearInterpolation` (generated; do not edit). -/
import LHL.Bench.Svd.CfLinearInterpolation
import LHL.WfCheck

namespace LHL.Bench.Svd.CfLinearInterpolation

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.CfLinearInterpolation
