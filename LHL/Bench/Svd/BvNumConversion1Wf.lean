/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `BvNumConversion1` (generated; do not edit). -/
import LHL.Bench.Svd.BvNumConversion1
import LHL.WfCheck

namespace LHL.Bench.Svd.BvNumConversion1

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.BvNumConversion1
