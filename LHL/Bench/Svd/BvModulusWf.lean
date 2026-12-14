/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `BvModulus` (generated; do not edit). -/
import LHL.Bench.Svd.BvModulus
import LHL.WfCheck

namespace LHL.Bench.Svd.BvModulus

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.BvModulus
