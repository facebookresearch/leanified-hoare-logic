/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecId2B2O3` (generated; do not edit). -/
import LHL.Bench.Svd.RecId2B2O3
import LHL.WfCheck

namespace LHL.Bench.Svd.RecId2B2O3

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecId2B2O3
