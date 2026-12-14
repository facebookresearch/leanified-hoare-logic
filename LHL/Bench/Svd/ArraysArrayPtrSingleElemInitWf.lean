/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysArrayPtrSingleElemInit` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysArrayPtrSingleElemInit
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysArrayPtrSingleElemInit

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysArrayPtrSingleElemInit
