/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysPartialModCountLimitedBase` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysPartialModCountLimitedBase
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysPartialModCountLimitedBase

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysPartialModCountLimitedBase
