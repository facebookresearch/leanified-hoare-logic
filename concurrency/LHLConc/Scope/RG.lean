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
  The rely-guarantee proof method for concurrent programs: what a task
  has in scope.

  The task predicate is `LHL.Conc.RG.ProgramProvable spec program`
  (`LHLConc/RG/Program.lean`): a rely-guarantee derivation of the program
  exists.  In scope: the logic (`LHLConc.RG`: assertions and actions,
  stability, the triple, its rules for every statement, `par`, calls by
  contract tables with recursion, cell ranges of arrays, the tactics
  `rg_*`), `ProgramProvable`, the concurrent notation
  (`LHLConc.Notation`), and the sequential WP calculus with its helpers
  (`LHL.WP.WPHelpers`) and its soundness (`LHL.WP.WPSoundAndComplete`),
  through which an atomic block's body is proved (`AtomicPost.of_wp`).

  A proof of the `_ok` theorem may not mention the semantics: the
  forbidden constants of `arms/conc-rg.json` (the concurrent `CStep`,
  `Reach`, `CSafe`, the step-indexed `SafeN`, `StepSafe`, `ValidN`, and
  the sequential `BigStep`, `Safe`, `ExactContracts`) bind the
  submission's own constants (`lhl-check`, C7).

  Untrusted; nothing is proved here.
-/
import LHLConc.RG
import LHLConc.RG.Program
import LHLConc.Notation
import LHL.WP.WPHelpers
