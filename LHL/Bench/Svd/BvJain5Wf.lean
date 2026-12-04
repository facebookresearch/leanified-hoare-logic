/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `BvJain5` (generated; do not edit). -/
import LHL.Bench.Svd.BvJain5
import LHL.WfCheck

namespace LHL.Bench.Svd.BvJain5

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.BvJain5
