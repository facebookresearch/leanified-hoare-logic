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
  `#std_axioms_only n`: an error unless the constant `n` depends on the
  standard axioms only (`propext`, `Classical.choice`, `Quot.sound`, or a
  subset); otherwise the fixed message `'n': standard axioms only`, so a
  `#guard_msgs` can check it whatever subset the constant uses.  Used by
  the clib assembly tests (`LHL/Tests/ClibAssembly/`).
-/
import Lean

namespace LHL.Tests.StdAxioms

open Lean Elab Command

elab "#std_axioms_only " id:ident : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverload id)
  let axs ← liftCoreM (collectAxioms n)
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.filter fun a => !std.contains a
  if bad.isEmpty then
    logInfo m!"'{n}': standard axioms only"
  else
    logError m!"'{n}' depends on non-standard axioms: {bad.toList}"

end LHL.Tests.StdAxioms
