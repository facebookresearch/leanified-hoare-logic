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
  Assembly of per-procedure statements: facts about tables shared by the
  four methods (untrusted; imported by no arm scope).

  * `specContracts_ext`: on a procedure the smaller table `F` defines,
    `specContracts F T` and `specContracts F' T` give the same contract
    when `F'` extends `F` (the arity check reads the same procedure).
  * `specContracts_post_eq`: postconditions never depend on the table.
  * `ForallSpecs S T`: `S p c` for every entry `(p, c)` of `T`, as a
    conjunction in the order of `T`; `ForallSpecs.specOf` turns it into
    the `∀ p c, specOf T p = some c → S p c` form the assembly theorems
    take.  The clib assembly tests (`LHL/Tests/ClibAssembly/`) build it
    from one hypothesis per entry of the contract table.
  * `table_ext_cons`: a driver whose procedures are `main` followed by the
    library's procedures extends the library's table, provided the
    library does not define `main` itself.
-/

import LHL.Logic.Tables

namespace LHL.Assembly

open LHL

/-- On a procedure `F` defines, extending `F` to `F'` leaves the contract
    of `specContracts` unchanged. -/
theorem specContracts_ext {F F' : ProcTable} (T : List (PName × Contract))
    (hF : ∀ q proc, F q = some proc → F' q = some proc) {q : PName} {proc : Proc}
    (hq : F q = some proc) : specContracts F' T q = specContracts F T q := by
  unfold specContracts
  cases specOf T q with
  | none => rfl
  | some s =>
      simp only [Contract.withArity, hq, hF q proc hq]

/-- The postconditions of `specContracts` do not depend on the table. -/
theorem specContracts_post_eq (F F' : ProcTable) (T : List (PName × Contract)) (q : PName) :
    (specContracts F T q).post = (specContracts F' T q).post := by
  unfold specContracts
  cases specOf T q <;> rfl

/-- `S p c` for every entry `(p, c)` of a contract list, in its order. -/
def ForallSpecs (S : PName → Contract → Prop) : List (PName × Contract) → Prop
  | [] => True
  | (p, c) :: t => S p c ∧ ForallSpecs S t

/-- The first entry for `p` satisfies `S`. -/
theorem ForallSpecs.specOf {S : PName → Contract → Prop} :
    ∀ {T : List (PName × Contract)}, ForallSpecs S T →
      ∀ p c, LHL.specOf T p = some c → S p c
  | [], _, _, _, h => nomatch h
  | (p', c') :: t, ⟨h₁, h₂⟩, p, c, h => by
      simp only [LHL.specOf] at h
      split at h
      · rename_i heq
        cases h
        subst heq
        exact h₁
      · exact ForallSpecs.specOf h₂ p c h

/-- A program whose procedures are `(m, mp)` followed by those of `L`
    extends `L`'s table when `L` does not define `m`. -/
theorem table_ext_cons {L P : Program} {m : PName} {mp : Proc}
    (hP : P.procs = (m, mp) :: L.procs) (hm : L.table m = none) :
    ∀ q proc, L.table q = some proc → P.table q = some proc := by
  intro q proc hq
  simp only [Program.table, tableOf, hP, findProc]
  split
  · rename_i heq
    subst heq
    simp only [Program.table, tableOf] at hm hq
    rw [hm] at hq
    cases hq
  · exact hq

end LHL.Assembly
