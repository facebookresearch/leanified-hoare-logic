/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecFibonacci02` (generated; do not edit). -/
import LHL.Bench.Svd.RecFibonacci02
import LHL.WfCheck

namespace LHL.Bench.Svd.RecFibonacci02

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecFibonacci02
