/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecMultCommutative` (generated; do not edit). -/
import LHL.Bench.Svd.RecMultCommutative
import LHL.WfCheck

namespace LHL.Bench.Svd.RecMultCommutative

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecMultCommutative
