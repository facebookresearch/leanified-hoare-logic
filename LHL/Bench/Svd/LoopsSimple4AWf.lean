/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsSimple4A` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsSimple4A
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsSimple4A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsSimple4A
