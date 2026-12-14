/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecAfterrecA` (generated; do not edit). -/
import LHL.Bench.Svd.RecAfterrecA
import LHL.WfCheck

namespace LHL.Bench.Svd.RecAfterrecA

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecAfterrecA
