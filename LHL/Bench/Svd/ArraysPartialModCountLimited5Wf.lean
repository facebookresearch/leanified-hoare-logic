/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysPartialModCountLimited5` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysPartialModCountLimited5
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysPartialModCountLimited5

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysPartialModCountLimited5
