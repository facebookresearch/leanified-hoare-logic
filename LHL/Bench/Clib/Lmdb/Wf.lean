/- SPDX-License-Identifier: Apache-2.0

   Well-formedness of the lmdb programs (generated; do not edit).
   Every procedure of the library is in each program's table. -/
import LHL.Bench.Clib.Lmdb.Code
import LHL.WfCheck

namespace LHL.Bench.Clib.Lmdb

theorem idListsProgram_wf : ∀ logn < 30, WfProgram (idListsProgram logn) := by decide

end LHL.Bench.Clib.Lmdb
