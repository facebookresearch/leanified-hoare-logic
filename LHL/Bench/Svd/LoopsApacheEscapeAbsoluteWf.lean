/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsApacheEscapeAbsolute` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsApacheEscapeAbsolute
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsApacheEscapeAbsolute

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsApacheEscapeAbsolute
