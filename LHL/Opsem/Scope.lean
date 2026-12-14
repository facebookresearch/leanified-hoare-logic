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
  The opsem proof method: what a task has in scope.

  The method is "prove `Holds`/`ProcHolds` from the definitions": the
  model works with the trusted core (`LHL.Core`: syntax, `evalExpr`,
  `BigStep`, `Safe`, `Holds`, `ProcHolds`), the surface notation
  (`LHL.Notation`), the reference interpreter
  (`LHL.Interp.Sound`: `run`, `run_sound`, `not_holds_of_*`,
  `not_procHolds_of_*`), and the shared data lemmas (`LHL.Lib.Data`:
  `List Int` arrays, `Int` indices, `upd`, the values of the operators;
  nothing about `evalExpr`, `BigStep` or `Safe`).  There is NO semantic
  lemma library: no evaluation lemmas (`LHL.Lib.Eval` is not in scope),
  no inversion lemmas, no rule for `seq`/`while`/`call`, no `wp`.  A proof
  writes its helper lemmas inside the proof file.

  The import closure is exactly `LHL.Core`, `LHL.Notation`,
  `LHL.Interp.Sound`, `LHL.Lib.Data` (checked by the library's tests): the
  interpreter's completeness (`LHL.Interp.Complete`), which would give a
  symbolic executor for free, and the fast interpreter with its
  equivalence lemmas (`LHL.Interp.Fast`, `LHL.Interp.Program`) are not in
  it.  Every theorem of `LHL.Interp.Sound` concludes `BigStep …`,
  `¬ Holds …` or `¬ ProcHolds …`: it produces executions, so it can only
  refute.

  Untrusted; nothing is proved here.
-/
import LHL.Notation
import LHL.Interp.Sound
import LHL.Lib.Data
