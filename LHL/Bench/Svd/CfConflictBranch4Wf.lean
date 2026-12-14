/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `CfConflictBranch4` (generated; do not edit). -/
import LHL.Bench.Svd.CfConflictBranch4
import LHL.WfCheck

namespace LHL.Bench.Svd.CfConflictBranch4

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.CfConflictBranch4
