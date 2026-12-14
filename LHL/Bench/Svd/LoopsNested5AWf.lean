/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsNested5A` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsNested5A
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsNested5A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsNested5A
