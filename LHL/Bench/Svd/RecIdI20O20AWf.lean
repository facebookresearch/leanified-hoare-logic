/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecIdI20O20A` (generated; do not edit). -/
import LHL.Bench.Svd.RecIdI20O20A
import LHL.WfCheck

namespace LHL.Bench.Svd.RecIdI20O20A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecIdI20O20A
