/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsArray2A` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsArray2A
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsArray2A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsArray2A
