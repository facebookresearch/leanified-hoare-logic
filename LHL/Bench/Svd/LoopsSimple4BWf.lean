/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsSimple4B` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsSimple4B
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsSimple4B

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsSimple4B
