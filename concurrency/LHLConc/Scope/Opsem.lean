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
  The concurrent opsem proof method: what a task has in scope.

  The method is "prove `CHolds` from the definitions": the model works
  with the trusted concurrent base (`LHLConc.Syntax`: `CCmd`, `CProgram`,
  `CSpec`; `LHLConc.Semantics`: runtime terms `Rt`, the step relation
  `CStep`, `Reach`, `CSafe`, `CProgram.IsEntryState`, `CHolds`), its
  notation (`LHLConc.Notation`), and what the sequential opsem method has
  (`LHL.Opsem.Scope`: the trusted core `LHL.Core`, `LHL.Notation`, the
  reference interpreter's refutation half `LHL.Interp.Sound`, the shared
  data lemmas `LHL.Lib.Data`).  There is NO semantic lemma library: no
  multi-step closure or inversion lemmas (`LHLConc.Lemmas` is not in
  scope), no adequacy with `BigStep` (`LHLConc.Adequacy`), no program
  logic (`LHLConc.RG`), no evaluation lemmas (`LHL.Lib.Eval`).  A proof
  writes its helper lemmas inside the proof file.

  The import closure is exactly `LHL.Core`, `LHL.Notation`,
  `LHL.Interp.Sound`, `LHL.Lib.Data`, `LHL.Opsem.Scope`,
  `LHLConc.Syntax`, `LHLConc.Semantics`, `LHLConc.Notation` (checked by
  `LHLConc/Tests/Scope.lean`).

  Untrusted; nothing is proved here.
-/
import LHL.Opsem.Scope
import LHLConc.Semantics
import LHLConc.Notation
