/- SPDX-License-Identifier: Apache-2.0

   Well-formedness of the skeetoscratch procedures (generated; do not edit).
   The library has no driver: each procedure is checked against the library's table. -/
import LHL.Bench.Clib.Skeetoscratch.Code
import LHL.WfCheck

namespace LHL.Bench.Clib.Skeetoscratch

set_option maxRecDepth 100000

/-- Every procedure of the library is well-formed against the library's
globals and procedures (the checker of `LHL.WfCheck`, procedure by
procedure). -/
theorem procs_wf : ∀ p proc, (p, proc) ∈ procs → WfProc library proc := by
  have h : library.procs.all (fun q => wfProcB (gvarSet library.ints)
      (gavarSet (arrNames library)) (procMap library.procs) q.2) = true := by decide
  intro p proc hmem
  have hp := List.all_eq_true.mp h (p, proc) hmem
  simp only [wfProcB, Bool.and_eq_true] at hp
  exact ⟨(nodup_names Var.name_injective _).mp hp.1, (wfCmdB_correct library _ _).mp hp.2⟩

/-- The procedure names are distinct (a table lookup finds the one listed). -/
theorem procs_nodup : (procs.map Prod.fst).Nodup := by decide

end LHL.Bench.Clib.Skeetoscratch
