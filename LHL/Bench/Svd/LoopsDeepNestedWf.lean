/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsDeepNested` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsDeepNested
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsDeepNested

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsDeepNested
