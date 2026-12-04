/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `BvRecHanoi03` (generated; do not edit). -/
import LHL.Bench.Svd.BvRecHanoi03
import LHL.WfCheck

namespace LHL.Bench.Svd.BvRecHanoi03

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.BvRecHanoi03
