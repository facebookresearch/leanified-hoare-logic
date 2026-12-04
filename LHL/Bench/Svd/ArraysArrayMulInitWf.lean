/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysArrayMulInit` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysArrayMulInit
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysArrayMulInit

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysArrayMulInit
