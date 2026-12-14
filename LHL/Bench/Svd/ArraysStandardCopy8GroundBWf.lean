/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysStandardCopy8GroundB` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysStandardCopy8GroundB
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysStandardCopy8GroundB

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysStandardCopy8GroundB
