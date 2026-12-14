/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `BvJain1` (generated; do not edit). -/
import LHL.Bench.Svd.BvJain1
import LHL.WfCheck

namespace LHL.Bench.Svd.BvJain1

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.BvJain1
