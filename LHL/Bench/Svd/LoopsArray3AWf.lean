/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsArray3A` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsArray3A
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsArray3A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsArray3A
