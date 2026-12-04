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
  Assembly of per-procedure statements, Hoare method (untrusted;
  imported by no arm scope).

  The clib per-procedure tasks prove each procedure `p` of a library
  against its entry `c_p` of the contract table `T`, in the library
  program `L` (`ProcHoare (specContracts L.table T) c_p L.table "p"`),
  and each driver's `main` in the driver program `P`
  (`MainHoare (specContracts P.table T) spec P`).  This file shows that
  the decomposition loses nothing: these statements together imply the
  whole-program task statement `ProgramProvable spec P`.

  * `HoareP.ext`: a derivation stays a derivation in a larger procedure
    table, under a contract table that agrees on every procedure the
    smaller table defines (a call can only reach those: the call rules
    ask `F p = some proc`).
  * `procHoare_ext`: `ProcHoare (specContracts F T) c F p` implies
    `ProcHoare (specContracts F' T) c F' p` when `F'` extends `F`.
  * `programProvable_of_procs`: from every entry of `T` proved on `L`,
    `main` proved on `P`, and `L.table ⊆ P.table`, the whole program.
-/

import LHL.Assembly.Tables
import LHL.Hoare.HoareHelpers

namespace LHL.Assembly.Hoare

open LHL LHL.Hoare

/-- **Table extension for derivations**: if `F'` extends `F` and the
    contracts `Γ'` are, on every procedure `F` defines, at least as weak
    in precondition and at least as strong in postcondition as `Γ`, a
    derivation under `F, Γ` is one under `F', Γ'`. -/
theorem HoareP.ext {F F' : ProcTable} {Γ Γ' : Contracts}
    (hF : ∀ q proc, F q = some proc → F' q = some proc)
    (hpre : ∀ q proc i, F q = some proc → (Γ q).pre i → (Γ' q).pre i)
    (hpost : ∀ q proc i e, F q = some proc → (Γ' q).post i e → (Γ q).post i e)
    {P : Assn} {c : Cmd} {Q : Exit → Prop} (h : HoareP F Γ P c Q) : HoareP F' Γ' P c Q := by
  induction h with
  | skip h => exact .skip h
  | lassign h => exact .lassign h
  | gassign h => exact .gassign h
  | store h => exact .store h
  | havocL h => exact .havocL h
  | havocG h => exact .havocG h
  | assert h => exact .assert h
  | assume h => exact .assume h
  | ret h => exact .ret h
  | retv h => exact .retv h
  | call h =>
      refine .call fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hp, hp', hq⟩ := h σ hσ
      exact ⟨vs, proc, ha, hF _ _ hp, hpre _ _ _ hp hp', fun e he => hq e (hpost _ _ _ _ hp he)⟩
  | lcall h =>
      refine .lcall fun σ hσ => ?_
      obtain ⟨vs, proc, ha, hp, hp', hq⟩ := h σ hσ
      exact ⟨vs, proc, ha, hF _ _ hp, hpre _ _ _ hp hp', fun e he => hq e (hpost _ _ _ _ hp he)⟩
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ite hb _ _ ih₁ ih₂ => exact .ite hb ih₁ ih₂
  | whileDo hI hb _ hf ih => exact .whileDo hI hb ih hf

/-- A derivation under `specContracts F T` is one under
    `specContracts F' T` in the larger table `F'`. -/
theorem HoareP.ext_specContracts {F F' : ProcTable} {T : List (PName × Contract)}
    (hF : ∀ q proc, F q = some proc → F' q = some proc)
    {P : Assn} {c : Cmd} {Q : Exit → Prop} (h : HoareP F (specContracts F T) P c Q) :
    HoareP F' (specContracts F' T) P c Q :=
  HoareP.ext hF (fun q _ _ hq hp => by rw [specContracts_ext T hF hq]; exact hp)
    (fun q _ _ _ hq hp => by rw [specContracts_ext T hF hq] at hp; exact hp) h

/-- **Extension lemma (Hoare)**: a procedure proved with the library's
    table `F` holds with any table `F'` extending it. -/
theorem procHoare_ext {F F' : ProcTable} {T : List (PName × Contract)} {c : Contract}
    {p : PName} (hF : ∀ q proc, F q = some proc → F' q = some proc)
    (h : ProcHoare (specContracts F T) c F p) : ProcHoare (specContracts F' T) c F' p := by
  obtain ⟨proc, hp, hb⟩ := h
  exact ⟨proc, hF _ _ hp, fun i hlen hpre => HoareP.ext_specContracts hF (hb i hlen hpre)⟩

/-- **Assembly (Hoare)**: every entry of `T` proved in the library
    program `L`, `main` proved in the driver `P`, and `P` extending `L`'s
    table give the whole-program task statement. -/
theorem programProvable_of_procs {L P : Program} {T : List (PName × Contract)} {s : Spec}
    (hsub : ∀ q proc, L.table q = some proc → P.table q = some proc)
    (hprocs : ∀ p c, specOf T p = some c → ProcHoare (specContracts L.table T) c L.table p)
    (hmain : MainHoare (specContracts P.table T) s P) : ProgramProvable s P :=
  LHL.Hoare.programProvable_of_specs (fun p c hc => procHoare_ext hsub (hprocs p c hc)) hmain

/-- `programProvable_of_procs` with the procedures given as one
    conjunction over `T` (`ForallSpecs`), as the assembly tests state
    them. -/
theorem programProvable_of_forall {L P : Program} {T : List (PName × Contract)} {s : Spec}
    (hsub : ∀ q proc, L.table q = some proc → P.table q = some proc)
    (hprocs : ForallSpecs (fun p c => ProcHoare (specContracts L.table T) c L.table p) T)
    (hmain : MainHoare (specContracts P.table T) s P) : ProgramProvable s P :=
  programProvable_of_procs hsub hprocs.specOf hmain

end LHL.Assembly.Hoare
