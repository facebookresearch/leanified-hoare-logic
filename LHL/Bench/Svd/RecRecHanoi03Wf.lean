/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `RecRecHanoi03` (generated; do not edit). -/
import LHL.Bench.Svd.RecRecHanoi03
import LHL.WfCheck

namespace LHL.Bench.Svd.RecRecHanoi03

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.RecRecHanoi03
