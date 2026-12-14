/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecAfterrecB` (generated; do not edit). -/
import LHL.Bench.Svd.RecAfterrecB
import LHL.WfCheck

namespace LHL.Bench.Svd.RecAfterrecB

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecAfterrecB
