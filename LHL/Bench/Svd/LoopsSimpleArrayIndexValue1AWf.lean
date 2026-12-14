/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsSimpleArrayIndexValue1A` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsSimpleArrayIndexValue1A
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsSimpleArrayIndexValue1A

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsSimpleArrayIndexValue1A
