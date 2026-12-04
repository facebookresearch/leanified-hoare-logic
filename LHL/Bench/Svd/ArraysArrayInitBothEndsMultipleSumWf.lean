/- SPDX-License-Identifier: Apache-2.0

  Well-formedness of the SV-COMP program `ArraysArrayInitBothEndsMultipleSum` (generated; do not edit). -/
import LHL.Bench.Svd.ArraysArrayInitBothEndsMultipleSum
import LHL.WfCheck

namespace LHL.Bench.Svd.ArraysArrayInitBothEndsMultipleSum

theorem program_wf : WfProgram program := by decide +kernel

end LHL.Bench.Svd.ArraysArrayInitBothEndsMultipleSum
