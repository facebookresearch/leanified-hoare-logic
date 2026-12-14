/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `BvJain4` (generated; do not edit). -/
import LHL.Bench.Svd.BvJain4
import LHL.WfCheck

namespace LHL.Bench.Svd.BvJain4

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.BvJain4
