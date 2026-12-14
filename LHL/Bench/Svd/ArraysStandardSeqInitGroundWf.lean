/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysStandardSeqInitGround` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysStandardSeqInitGround
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysStandardSeqInitGround

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysStandardSeqInitGround
