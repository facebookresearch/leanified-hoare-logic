/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysStandardInit2GroundB` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysStandardInit2GroundB
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysStandardInit2GroundB

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysStandardInit2GroundB
