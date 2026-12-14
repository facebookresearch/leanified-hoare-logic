/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `BvParity` (generated; do not edit). -/
import LHL.Bench.Svd.BvParity
import LHL.WfCheck

namespace LHL.Bench.Svd.BvParity

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.BvParity
