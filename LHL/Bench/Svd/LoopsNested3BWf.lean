/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsNested3B` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsNested3B
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsNested3B

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsNested3B
