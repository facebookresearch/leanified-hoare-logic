/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsArray2B` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsArray2B
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsArray2B

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsArray2B
