/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `XcspHaystacks09` (generated; do not edit). -/
import LHL.Bench.Svd.XcspHaystacks09
import LHL.WfCheck

namespace LHL.Bench.Svd.XcspHaystacks09

set_option maxRecDepth 100000 in
theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.XcspHaystacks09
