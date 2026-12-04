/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `CfBranch2` (generated; do not edit). -/
import LHL.Bench.Svd.CfBranch2
import LHL.WfCheck

namespace LHL.Bench.Svd.CfBranch2

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.CfBranch2
