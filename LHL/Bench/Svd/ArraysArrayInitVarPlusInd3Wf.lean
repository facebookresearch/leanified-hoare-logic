/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysArrayInitVarPlusInd3` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysArrayInitVarPlusInd3
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysArrayInitVarPlusInd3

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysArrayInitVarPlusInd3
