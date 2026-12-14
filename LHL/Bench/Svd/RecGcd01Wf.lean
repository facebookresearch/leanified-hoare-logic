/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecGcd01` (generated; do not edit). -/
import LHL.Bench.Svd.RecGcd01
import LHL.WfCheck

namespace LHL.Bench.Svd.RecGcd01

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecGcd01
