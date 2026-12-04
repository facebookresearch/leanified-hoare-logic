/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `XcspHaystacks07` (generated; do not edit). -/
import LHL.Bench.Svd.XcspHaystacks07
import LHL.WfCheck

namespace LHL.Bench.Svd.XcspHaystacks07

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.XcspHaystacks07
