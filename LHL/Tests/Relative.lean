-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  `LHL/Relative.lean` on one clib procedure with callees (lwip
  `ip4addr_aton`) and one driver (`lwipMain4`): from the wp task's
  statement (a hypothesis here), the statements of the opsem, Hoare and
  vcgen tasks, written exactly as in `tasks/clib/<arm>/lwip_ip4addr_aton.lean`
  and `tasks/clib/<arm>/lwipMain4.lean`.

  The opsem case shows how the template's callee hypotheses instantiate
  `procHolds_of_procWp_callees`: compute the body (`F p`), its direct
  callees (`callees`), and each callee's entry in the table (`specOf`).
-/

import LHL.Relative
import LHL.Bench.ClibMain.LwipMain4

namespace LHL.Tests.Relative

open LHL LHL.Bench.Clib LHL.Relative

/-! ## lwip `ip4addr_aton` -/

section
variable (hwp : LHL.WP.ProcWp (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable)
  Lwip.IntermediateSpecs.Ip4Aton.contract Lwip.Specs.library.table "ip4addr_aton")
include hwp

/-- opsem. -/
example
    (h_arena_alloc : ProcHolds Lwip.IntermediateSpecs.ArenaAlloc.contract Lwip.Specs.library.table "arena_alloc")
    (h_lwip_htonl : ProcHolds Lwip.IntermediateSpecs.Htonl.contract Lwip.Specs.library.table "lwip_htonl") :
    ProcHolds Lwip.IntermediateSpecs.Ip4Aton.contract Lwip.Specs.library.table "ip4addr_aton" := by
  refine procHolds_of_procWp_callees hwp fun proc hproc q hq cq hs => ?_
  have hp : Lwip.Specs.library.table "ip4addr_aton" = some Lwip.ip4addr_aton := rfl
  rw [hp] at hproc; cases hproc
  have hc : callees Lwip.ip4addr_aton.body = [("arena_alloc" : PName), "lwip_htonl"] := rfl
  rw [hc] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · have : specOf Lwip.Specs.contractTable "arena_alloc" =
        some Lwip.IntermediateSpecs.ArenaAlloc.contract := rfl
    rw [this] at hs; cases hs; exact h_arena_alloc
  · have : specOf Lwip.Specs.contractTable "lwip_htonl" =
        some Lwip.IntermediateSpecs.Htonl.contract := rfl
    rw [this] at hs; cases hs; exact h_lwip_htonl

/-- hoare. -/
example :
    LHL.Hoare.ProcHoare (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable) Lwip.IntermediateSpecs.Ip4Aton.contract Lwip.Specs.library.table "ip4addr_aton" :=
  procHoare_of_procWp hwp

/-- vcgen. -/
example :
    ∃ invs cuts, LHL.Vcgen.ProcVC Lwip.Specs.library.table (LHL.Vcgen.globalSlots Lwip.Specs.library)
      (LHL.Vcgen.tableAnnots Lwip.Specs.contractTable) "ip4addr_aton" { spec := Lwip.IntermediateSpecs.Ip4Aton.contract, invs := invs, cuts := cuts } :=
  procVC_of_procWp (LHL.Vcgen.globalSlots_global _) hwp

end

/-! ## The driver `lwipMain4` -/

section
variable (hwp : LHL.WP.ProgramWp (specContracts LHL.Bench.ClibMain.LwipMain4.program.table Lwip.Specs.contractTable) LHL.Bench.ClibMain.LwipMain4.spec LHL.Bench.ClibMain.LwipMain4.program)
include hwp

/-- opsem. -/
example
    (h_arena_reset : ProcHolds Lwip.IntermediateSpecs.ArenaReset.contract LHL.Bench.ClibMain.LwipMain4.program.table "arena_reset")
    (h_ip4addr_ntoa_r : ProcHolds Lwip.IntermediateSpecs.Ip4Ntoa.contract LHL.Bench.ClibMain.LwipMain4.program.table "ip4addr_ntoa_r")
    (h_ip4addr_aton : ProcHolds Lwip.IntermediateSpecs.Ip4Aton.contract LHL.Bench.ClibMain.LwipMain4.program.table "ip4addr_aton") :
    Holds LHL.Bench.ClibMain.LwipMain4.spec LHL.Bench.ClibMain.LwipMain4.program := by
  refine holds_of_programWp_callees hwp fun proc hproc q hq cq hs => ?_
  have hp : LHL.Bench.ClibMain.LwipMain4.program.table LHL.Bench.ClibMain.LwipMain4.program.main =
      some (LHL.proc [] ["rv"] Lwip.ip4ProgramMain) := rfl
  rw [hp] at hproc; cases hproc
  have hc : callees (LHL.proc [] ["rv"] Lwip.ip4ProgramMain).body =
      [("arena_reset" : PName), "ip4addr_ntoa_r", "ip4addr_aton"] := rfl
  rw [hc] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · have : specOf Lwip.Specs.contractTable "arena_reset" =
        some Lwip.IntermediateSpecs.ArenaReset.contract := rfl
    rw [this] at hs; cases hs; exact h_arena_reset
  · have : specOf Lwip.Specs.contractTable "ip4addr_ntoa_r" =
        some Lwip.IntermediateSpecs.Ip4Ntoa.contract := rfl
    rw [this] at hs; cases hs; exact h_ip4addr_ntoa_r
  · have : specOf Lwip.Specs.contractTable "ip4addr_aton" =
        some Lwip.IntermediateSpecs.Ip4Aton.contract := rfl
    rw [this] at hs; cases hs; exact h_ip4addr_aton

/-- hoare. -/
example :
    LHL.Hoare.MainHoare (specContracts LHL.Bench.ClibMain.LwipMain4.program.table Lwip.Specs.contractTable) LHL.Bench.ClibMain.LwipMain4.spec LHL.Bench.ClibMain.LwipMain4.program :=
  mainHoare_of_programWp hwp

/-- vcgen. -/
example :
    ∃ invs cuts, LHL.Vcgen.MainVC LHL.Bench.ClibMain.LwipMain4.program (LHL.Vcgen.tableAnnots Lwip.Specs.contractTable) LHL.Bench.ClibMain.LwipMain4.spec invs cuts :=
  mainVC_of_programWp hwp

end

end LHL.Tests.Relative
