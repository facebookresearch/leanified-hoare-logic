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
  Executable semantics of LHL (untrusted, proved against `LHL/Core.lean`).

  * `LHL.Interp.Sound`: the reference fuel interpreter `run` on Core's
    `State` (havoc reads an oracle list), `run_sound` against `BigStep`,
    `runRefutes`, and the refutation lemmas on `run`
    (`not_holds_of_{bigStep,run}_*`, `not_holds_of_runRefutes`, and the
    `not_procHolds_of_*` twins).  Imports only `LHL.Core`; this is the part
    the opsem arm sees (`LHL.Opsem`).
  * `LHL.Interp.Complete`: `run_complete`, `bigStep_iff_run`.
  * `LHL.Interp.Fast`: the same algorithm on hash maps and in-place arrays
    (`frun`), `frun_toRes` (exact agreement with `run`), `frun_sound`,
    `frun_complete`.
  * `LHL.Interp.Program`: concrete entry states (`entryState`,
    `isEntryState_entryState`), `Program.exec`, `execProc`, and the fast
    refutation lemmas `not_holds_of_exec_*` / `not_procHolds_of_execProc_*`.
  * `LHL.Interp.Entry` (not imported here): kernel-reducible entry states
    (`mkEntry`, `entryOf`, `isEntryState_mkEntry`), `runMain`, and the
    refutation lemmas `not_holds_of_runMain*` on them.

  Kernel or compiled: the kernel reduces `run` (so `decide` proves a
  refutation `runRefutes (run …) bad = true` on a small concrete program,
  see `LHL/Tests/Interp.lean`), but not `frun` (`Std.HashMap` hashes
  through opaque `String.hash`/`USize` code); `frun` is for compiled
  evaluation: witnesses, difftests, large runs (`LHL/Tests/InterpPerf.lean`).
-/
import LHL.Interp.Sound
import LHL.Interp.Complete
import LHL.Interp.Fast
import LHL.Interp.Program
