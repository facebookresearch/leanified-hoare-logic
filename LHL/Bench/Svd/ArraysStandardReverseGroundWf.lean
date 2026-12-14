/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysStandardReverseGround` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysStandardReverseGround
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysStandardReverseGround

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysStandardReverseGround
