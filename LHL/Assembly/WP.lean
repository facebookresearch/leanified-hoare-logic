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
  Assembly of per-procedure statements, wp method (untrusted; imported
  by no arm scope).

  The clib per-procedure tasks prove each procedure `p` of a library
  against its entry `c_p` of the contract table `T`, in the library
  program `L` (`ProcWp (specContracts L.table T) c_p L.table "p"`), and
  each driver's `main` in the driver program `P`
  (`ProgramWp (specContracts P.table T) spec P`).  This file shows that
  the decomposition loses nothing: these statements together imply the
  whole-program task statement `ProgramProvable spec P`.

  * `WpD.ext`: a derivation stays a derivation in a larger procedure
    table, under a contract table that agrees on every procedure the
    smaller table defines (a call can only reach those: the call rules
    ask `F p = some proc`).
  * `procWp_ext`: `ProcWp (specContracts F T) c F p` implies
    `ProcWp (specContracts F' T) c F' p` when `F'` extends `F`.
  * `programProvable_of_procs`: from every entry of `T` proved on `L`,
    `main` proved on `P`, and `L.table ⊆ P.table`, the whole program.
-/

import LHL.Assembly.Tables
import LHL.WP.WPHelpers

namespace LHL.Assembly.WP

open LHL LHL.WP

/-- **Table extension for derivations**: if `F'` extends `F` and the
    contracts `Γ'` are, on every procedure `F` defines, at least as weak
    in precondition and at least as strong in postcondition as `Γ`, a
    derivation under `F, Γ` is one under `F', Γ'`. -/
theorem WpD.ext {F F' : ProcTable} {Γ Γ' : Contracts}
    (hF : ∀ q proc, F q = some proc → F' q = some proc)
    (hpre : ∀ q proc i, F q = some proc → (Γ q).pre i → (Γ' q).pre i)
    (hpost : ∀ q proc i e, F q = some proc → (Γ' q).post i e → (Γ q).post i e)
    {c : Cmd} {Q : Exit → Prop} {σ : State} (h : WpD F Γ c Q σ) : WpD F' Γ' c Q σ := by
  induction h with
  | skip h => exact .skip h
  | lassign he h => exact .lassign he h
  | gassign he h => exact .gassign he h
  | store hi hv h0 hlt h => exact .store hi hv h0 hlt h
  | havocL h => exact .havocL h
  | havocG h => exact .havocG h
  | assert hb h => exact .assert hb h
  | assume_true hb h => exact .assume_true hb h
  | assume_false hb => exact .assume_false hb
  | ret h => exact .ret h
  | retv he h => exact .retv he h
  | seq M _ _ ih₁ ih₂ => exact .seq M ih₁ ih₂
  | ite_true hb _ ih => exact .ite_true hb ih
  | ite_false hb _ ih => exact .ite_false hb ih
  | whileDo I hI hb _ hf ih => exact .whileDo I hI hb ih hf
  | call ha hp hp' hq =>
      exact .call ha (hF _ _ hp) (hpre _ _ _ hp hp') (fun e he => hq e (hpost _ _ _ _ hp he))
  | lcall ha hp hp' hq =>
      exact .lcall ha (hF _ _ hp) (hpre _ _ _ hp hp') (fun e he => hq e (hpost _ _ _ _ hp he))

/-- A derivation under `specContracts F T` is one under
    `specContracts F' T` in the larger table `F'`. -/
theorem WpD.ext_specContracts {F F' : ProcTable} {T : List (PName × Contract)}
    (hF : ∀ q proc, F q = some proc → F' q = some proc)
    {c : Cmd} {Q : Exit → Prop} {σ : State} (h : WpD F (specContracts F T) c Q σ) :
    WpD F' (specContracts F' T) c Q σ :=
  WpD.ext hF (fun q _ _ hq hp => by rw [specContracts_ext T hF hq]; exact hp)
    (fun q _ _ _ hq hp => by rw [specContracts_ext T hF hq] at hp; exact hp) h

/-- **Extension lemma (wp)**: a procedure proved with the library's table
    `F` holds with any table `F'` extending it. -/
theorem procWp_ext {F F' : ProcTable} {T : List (PName × Contract)} {c : Contract} {p : PName}
    (hF : ∀ q proc, F q = some proc → F' q = some proc)
    (h : ProcWp (specContracts F T) c F p) : ProcWp (specContracts F' T) c F' p := by
  obtain ⟨proc, hp, hb⟩ := h
  exact ⟨proc, hF _ _ hp, fun i hlen hpre => WpD.ext_specContracts hF (hb i hlen hpre)⟩

/-- **Assembly (wp)**: every entry of `T` proved in the library program
    `L`, `main` proved in the driver `P`, and `P` extending `L`'s table
    give the whole-program task statement. -/
theorem programProvable_of_procs {L P : Program} {T : List (PName × Contract)} {s : Spec}
    (hsub : ∀ q proc, L.table q = some proc → P.table q = some proc)
    (hprocs : ∀ p c, specOf T p = some c → ProcWp (specContracts L.table T) c L.table p)
    (hmain : ProgramWp (specContracts P.table T) s P) : ProgramProvable s P :=
  LHL.WP.programProvable_of_specs (fun p c hc => procWp_ext hsub (hprocs p c hc)) hmain

/-- `programProvable_of_procs` with the procedures given as one
    conjunction over `T` (`ForallSpecs`), as the assembly tests state
    them. -/
theorem programProvable_of_forall {L P : Program} {T : List (PName × Contract)} {s : Spec}
    (hsub : ∀ q proc, L.table q = some proc → P.table q = some proc)
    (hprocs : ForallSpecs (fun p c => ProcWp (specContracts L.table T) c L.table p) T)
    (hmain : ProgramWp (specContracts P.table T) s P) : ProgramProvable s P :=
  programProvable_of_procs hsub hprocs.specOf hmain

end LHL.Assembly.WP
