/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `XcspAllInterval009` (generated; do not edit). -/
import LHL.Bench.Svd.XcspAllInterval009
import LHL.WfCheck

namespace LHL.Bench.Svd.XcspAllInterval009

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.XcspAllInterval009
