/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `LoopsNestedDelayNd` (generated; do not edit). -/
import LHL.Bench.Svd.LoopsNestedDelayNd
import LHL.WfCheck

namespace LHL.Bench.Svd.LoopsNestedDelayNd

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.LoopsNestedDelayNd
