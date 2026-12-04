/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysSortingBubblesortGroundB` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysSortingBubblesortGroundB
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysSortingBubblesortGroundB

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysSortingBubblesortGroundB
