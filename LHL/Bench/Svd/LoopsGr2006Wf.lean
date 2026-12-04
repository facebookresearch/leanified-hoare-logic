/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsGr2006` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsGr2006
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsGr2006

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsGr2006
