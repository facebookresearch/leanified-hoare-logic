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
  Presentation of the Lean messages `lhl-elab` reports to the model
  (docs/PROTOCOL.md §10.5).  Nothing here is trusted or reaches a verdict.

  `registerNameDelabs` installs, as builtin delaborators of the running
  process, the printing of `Var.mk "x"` (and `GVar.mk`, `GAVar.mk`,
  `PName.mk` applied to a string literal) as the literal `"x"`, which
  elaborates back to the same term through the `Coe String _` instances of
  `LHL.Notation`.  Without it every variable prints as `{ name := "x" }`.

  The delaborators live in this process only: no library module declares
  them, so the library, the templates and the frozen statements (printed by
  `lhl-elab --template`, which does not register them) are unchanged.
  They must be registered before the environment is created
  (`processHeader`), which copies the builtin table.  `pp.explicit` turns
  them off.
-/
import Lean

open Lean PrettyPrinter Delaborator SubExpr

namespace LhlGrade

/-- `C.mk "x"` as `"x"`, when the argument is a string literal. -/
def delabNameLit : Delab := do
  let e ← getExpr
  unless e.getAppNumArgs == 1 do failure
  if ← getPPOption getPPExplicit then failure
  match e.appArg!.consumeMData with
  | .lit (.strVal s) => return quote s
  | _ => failure

/-- The one-field `name : String` structures of `LHL.Core`. -/
def nameConstructors : List Name := [`LHL.Var.mk, `LHL.GVar.mk, `LHL.GAVar.mk, `LHL.PName.mk]

/-- Register `delabNameLit` for every `nameConstructors` application. -/
def registerNameDelabs : IO Unit :=
  for c in nameConstructors do
    delabAttribute.addBuiltin (`app ++ c) ``delabNameLit delabNameLit

end LhlGrade
