/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `CfLinearInterpolation2` (generated; do not edit). -/
import LHL.Bench.Svd.CfLinearInterpolation2
import LHL.WfCheck

namespace LHL.Bench.Svd.CfLinearInterpolation2

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.CfLinearInterpolation2
