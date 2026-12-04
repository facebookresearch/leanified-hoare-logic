/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecFibonacci03` (generated; do not edit). -/
import LHL.Bench.Svd.RecFibonacci03
import LHL.WfCheck

namespace LHL.Bench.Svd.RecFibonacci03

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecFibonacci03
