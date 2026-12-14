/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysArrayMonotonic` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysArrayMonotonic
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysArrayMonotonic

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysArrayMonotonic
