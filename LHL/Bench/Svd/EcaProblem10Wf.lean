/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `EcaProblem10` (generated; do not edit). -/
import LHL.Bench.Svd.EcaProblem10
import LHL.WfCheck

namespace LHL.Bench.Svd.EcaProblem10

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.EcaProblem10
