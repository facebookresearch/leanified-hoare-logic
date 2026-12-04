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
  One wp reference per task shows the task true in all four arms
  (untrusted; outside every arm scope: no task template imports it, and
  no arm scope reaches it).

  For the clib per-procedure tasks, with `Γ = specContracts F T`:

  * `LHL/Relative/Opsem.lean`: `ProcWp Γ c F p`, with `ProcHolds` of the
    direct callees of `p` that have a contract in `T`, gives
    `ProcHolds c F p` (`procHolds_of_procWp_callees`); for a driver,
    `holds_of_programWp_callees`.
  * `LHL/Relative/Hoare.lean`: `ProcWp Γ c F p → ProcHoare Γ c F p` and
    `ProgramWp Γ s P → MainHoare Γ s P`, for any `Γ`.
  * `LHL/Relative/Vcgen.lean`: `ProcWp Γ c F p` gives invariants and cuts
    for `ProcVC F U (tableAnnots T) p` (`procVC_of_procWp`), and
    `ProgramWp` gives them for `MainVC` (`mainVC_of_programWp`).

  `LHL/Tests/Relative.lean` instantiates all three on lwip
  `ip4addr_aton` and the driver `lwipMain4`, in the templates' statements.
-/

import LHL.Relative.Opsem
import LHL.Relative.Hoare
import LHL.Relative.Vcgen
