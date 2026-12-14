/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `BvGcd4` (generated; do not edit). -/
import LHL.Bench.Svd.BvGcd4
import LHL.WfCheck

namespace LHL.Bench.Svd.BvGcd4

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.BvGcd4
