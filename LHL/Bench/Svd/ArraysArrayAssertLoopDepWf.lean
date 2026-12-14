/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysArrayAssertLoopDep` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysArrayAssertLoopDep
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysArrayAssertLoopDep

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysArrayAssertLoopDep
