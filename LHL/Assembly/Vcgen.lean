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
  Assembly of per-procedure statements, vcgen method (untrusted;
  imported by no arm scope).

  The clib per-procedure tasks prove each procedure `p` of a library
  against its entry `c_p` of the contract table `T`, in the library
  program `L`, with invariants and cuts of their own choosing:
  `∃ invs cuts, ProcVC L.table (globalSlots L) (tableAnnots T) "p"
  { spec := c_p, invs, cuts }`; and each driver's `main` in the driver
  program `P`: `∃ invs cuts, MainVC P (tableAnnots T) spec invs cuts`.
  This file shows that the decomposition loses nothing: these statements
  together imply the whole-program task statement `ProgramProvable spec P`.

  * `rel_ext`, `vcj_ext`: the generator's conditions in a procedure
    table `F` imply those in a larger table `F'`, under contracts with
    the same postconditions and, on every procedure `F` defines, a weaker
    precondition (a call's conditions ask `(F p).isSome`).
  * `procVC_ext`: `ProcVC F U A p a` implies `ProcVC F' U A p a` when `F'`
    extends `F` and `F` defines `p`.  The last hypothesis is needed:
    `ProcVC` quantifies over `F p = some proc`, so it holds vacuously
    when `F` does not define `p`, while `F'` may.
  * `programProvable_of_procs`: the per-procedure invariants and cuts
    are gathered into one annotation list (`withInvs T f`, the choice of
    `f` by `Classical.axiomOfChoice`); calls only see `annContracts`,
    which depends on the annotations' contracts and arity checks alone,
    so it is `annContracts F (tableAnnots T)` whatever the invariants
    (`annContracts_withInvs`).  The global slots of `L` and `P` must be
    the same (frames are drawn from them), and every entry of `T` must
    be a procedure of `L` (see `procVC_ext`).
-/

import LHL.Assembly.Tables
import LHL.Vcgen.VcgenHelpers

namespace LHL.Assembly.Vcgen

open LHL LHL.Vcgen

/-! ## Table extension for the generator -/

/-- The join relation reads contracts through their postconditions only
    and never reads the procedure table. -/
theorem rel_ext {F F' : ProcTable} {Γ Γ' : Contracts} {U V : List Slot} {σ₀ : State}
    (hpost : ∀ q, (Γ q).post = (Γ' q).post) (c : ACmd) :
    ∀ {k : Ix} {σ σ' : State}, rel F Γ U V σ₀ k c σ σ' → rel F' Γ' U V σ₀ k c σ σ' := by
  induction c with
  | skip | lassign | gassign | store | havocL | havocG | assert | assume | ret | retv =>
      exact fun h => h
  | whileDo => exact fun h => h
  | call p args =>
      intro _ _ _ h
      simp only [rel, callPost, hpost] at h ⊢
      exact h
  | lcall x p args =>
      intro _ _ _ h
      simp only [rel, callPost, hpost] at h ⊢
      exact h
  | seq c₁ c₂ ih₁ ih₂ =>
      intro _ _ _ h
      obtain ⟨σm, h₁, h₂⟩ := h
      exact ⟨σm, ih₁ h₁, ih₂ h₂⟩
  | ite b c₁ c₂ cut ih₁ ih₂ =>
      intro _ _ _ h
      simp only [rel] at h ⊢
      exact OkThen.mono (fun _ h => h.imp (fun h => ⟨h.1, ih₁ h.2⟩) (fun h => ⟨h.1, ih₂ h.2⟩)) h

/-- **Table extension for the generator** (with consequence on `K`): if
    `F'` extends `F`, the contracts `Γ'` have the postconditions of `Γ`
    and, on every procedure `F` defines, weaker preconditions, the
    conditions under `F, Γ` imply those under `F', Γ'`. -/
theorem vcj_ext {F F' : ProcTable} {Γ Γ' : Contracts} {U V : List Slot} {σ₀ : State}
    {R : Exit → Prop}
    (hF : ∀ q proc, F q = some proc → F' q = some proc)
    (hpre : ∀ q i, (F q).isSome = true → (Γ q).pre i → (Γ' q).pre i)
    (hpost : ∀ q, (Γ q).post = (Γ' q).post) (c : ACmd) :
    ∀ {k : Ix} {K K' : State → Prop} {σ : State}, (∀ σ, K σ → K' σ) →
      vcj F Γ U V σ₀ R k c K σ → vcj F' Γ' U V σ₀ R k c K' σ := by
  have hsome : ∀ q, (F q).isSome = true → (F' q).isSome = true := by
    intro q h
    obtain ⟨proc, hp⟩ := Option.isSome_iff_exists.mp h
    rw [hF q proc hp]; rfl
  induction c with
  | skip => intro _ _ _ _ hK h; exact hK _ h
  | lassign | gassign =>
      intro _ _ _ _ hK h
      simp only [vcj, At, Rest] at h ⊢
      exact OkThen.mono (fun _ => hK _) h
  | store =>
      intro _ _ _ _ hK h
      simp only [vcj, At, Rest, Lbl] at h ⊢
      exact OkThen.mono (fun _ => OkThen.mono fun _ h => ⟨h.1, hK _ h.2⟩) h
  | havocL | havocG =>
      intro _ _ _ _ hK h
      simp only [vcj] at h ⊢
      exact fun v => hK _ (h v)
  | assert =>
      intro _ _ _ _ hK h
      simp only [vcj, At, Rest] at h ⊢
      exact OkThen.mono (fun _ h => ⟨h.1, hK _ h.2⟩) h
  | assume =>
      intro _ _ _ _ hK h
      simp only [vcj, At, Rest, Hyp] at h ⊢
      exact OkThen.mono (fun _ h ha => hK _ (h ha)) h
  | ret => intro _ _ _ _ _ h; exact h
  | retv => intro _ _ _ _ _ h; exact h
  | call p args =>
      intro _ _ _ _ hK h
      simp only [vcj, At, Rest, callVC, Lbl, Hyp] at h ⊢
      exact OkThen.mono (fun _ h => ⟨hsome _ h.1, hpre _ _ h.1 h.2.1,
        fun e he => hK _ (h.2.2 e (by rw [hpost]; exact he))⟩) h
  | lcall x p args =>
      intro _ _ _ _ hK h
      simp only [vcj, At, Rest, callVC, Lbl, Hyp] at h ⊢
      exact OkThen.mono (fun _ h => ⟨hsome _ h.1, hpre _ _ h.1 h.2.1,
        fun e he => retThen.mono (fun _ => hK _) (h.2.2 e (by rw [hpost]; exact he))⟩) h
  | seq c₁ c₂ ih₁ ih₂ =>
      intro _ _ _ _ hK h
      simp only [vcj] at h ⊢
      exact ih₁ (fun _ => ih₂ hK) h
  | ite b c₁ c₂ cut ih₁ ih₂ =>
      intro _ _ _ _ hK h
      have hrel := @rel_ext F' F Γ' Γ U V σ₀ (fun q => (hpost q).symm)
      cases cut with
      | none =>
          simp only [vcj, At, Rest, Hyp] at h ⊢
          exact ⟨OkThen.mono (fun _ h => ⟨fun hc => ih₁ (fun _ => id) (h.1 hc),
              fun hc => ih₂ (fun _ => id) (h.2 hc)⟩) h.1,
            fun σ' hr => hK _ (h.2 σ' (hrel _ hr))⟩
      | some φ =>
          simp only [vcj, At, Rest, Hyp] at h ⊢
          exact ⟨OkThen.mono (fun _ h => ⟨fun hc => ih₁ (fun _ => id) (h.1 hc),
              fun hc => ih₂ (fun _ => id) (h.2 hc)⟩) h.1,
            fun σ' hφ hf => hK _ (h.2 σ' hφ hf)⟩
  | whileDo inv b c ih =>
      intro _ _ _ _ hK h
      simp only [vcj, At, Rest, Hyp, Lbl] at h ⊢
      exact ⟨h.1, fun σ' hi hf => OkThen.mono
        (fun _ h => ⟨fun hg => ih (fun _ => id) (h.1 hg), fun hg => hK _ (h.2 hg)⟩)
        (h.2 σ' hi hf)⟩

/-! ## `annContracts` under a larger table -/

/-- The postconditions of `annContracts` do not depend on the table. -/
theorem annContracts_post_eq (F F' : ProcTable) (A : Annots) (q : PName) :
    (annContracts F A q).post = (annContracts F' A q).post := by
  unfold annContracts
  cases findAnn A q with
  | none => rfl
  | some a => rw [ProcAnn.contract_post, ProcAnn.contract_post]

/-- On a procedure `F` defines, the precondition of `annContracts` is the
    same in a larger table. -/
theorem annContracts_pre_ext {F F' : ProcTable} {A : Annots} {q : PName} {i : InitialState}
    (hF : ∀ q proc, F q = some proc → F' q = some proc) (hq : (F q).isSome = true)
    (h : (annContracts F A q).pre i) : (annContracts F' A q).pre i := by
  obtain ⟨proc, hp⟩ := Option.isSome_iff_exists.mp hq
  unfold annContracts at h ⊢
  cases hfa : findAnn A q with
  | none => rw [hfa] at h; exact h
  | some a =>
      rw [hfa] at h
      change (a.contract F q).pre i at h
      change (a.contract F' q).pre i
      rw [ProcAnn.contract_pre] at h ⊢
      refine ⟨fun ha proc' hp' => ?_, h.2⟩
      rw [hF q proc hp] at hp'
      cases hp'
      exact h.1 ha proc hp

/-- **Extension lemma (vcgen)**: a procedure's conditions proved with the
    library's table `F` hold with any table `F'` extending it, provided
    `F` defines the procedure (otherwise `ProcVC F` is vacuous). -/
theorem procVC_ext {F F' : ProcTable} {U : List Slot} {A : Annots} {p : PName} {a : ProcAnn}
    (hF : ∀ q proc, F q = some proc → F' q = some proc) (hp : (F p).isSome = true)
    (h : ProcVC F U A p a) : ProcVC F' U A p a := by
  intro proc hp' i hpre har
  obtain ⟨proc₀, h₀⟩ := Option.isSome_iff_exists.mp hp
  have h₁ := hF _ _ h₀
  rw [hp'] at h₁
  cases h₁
  have hv := h proc h₀ i hpre har
  unfold InProc at hv ⊢
  exact vcj_ext hF (fun _ _ hq h => annContracts_pre_ext hF hq h) (annContracts_post_eq F F' A) _
    (fun _ => id) hv

/-! ## One annotation list from per-procedure invariants -/

/-- The annotations of `T` with the invariants and cuts `f p` for the
    entry of `p`. -/
def withInvs (T : List (PName × Contract)) (f : PName → List Inv × List (Option Inv)) : Annots :=
  T.map fun x => (x.1, { spec := x.2, invs := (f x.1).1, cuts := (f x.1).2 })

theorem findAnn_map (T : List (PName × Contract)) (g : PName → Contract → ProcAnn) (p : PName) :
    findAnn (T.map fun x => (x.1, g x.1 x.2)) p = (specOf T p).map (g p) := by
  induction T with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨p', c'⟩ := hd
      simp only [List.map, findAnn, specOf]
      split
      · rename_i heq
        subst heq
        rfl
      · exact ih

/-- Calls see the same contracts whatever invariants and cuts the
    annotations carry. -/
theorem annContracts_withInvs (F : ProcTable) (T : List (PName × Contract))
    (f : PName → List Inv × List (Option Inv)) :
    annContracts F (withInvs T f) = annContracts F (tableAnnots T) := by
  funext p
  simp only [annContracts, withInvs, tableAnnots]
  rw [findAnn_map T (fun q c => { spec := c, invs := (f q).1, cuts := (f q).2 }),
    findAnn_map T (fun _ c => { spec := c })]
  cases specOf T p <;> rfl

theorem procVC_congr {F : ProcTable} {U : List Slot} {A A' : Annots} {p : PName} {a : ProcAnn}
    (h : annContracts F A = annContracts F A') : ProcVC F U A p a ↔ ProcVC F U A' p a := by
  unfold ProcVC; rw [h]

theorem mainVC_congr {P : Program} {A A' : Annots} {s : Spec} {invs : List Inv}
    {cuts : List (Option Inv)} (h : annContracts P.table A = annContracts P.table A') :
    MainVC P A s invs cuts ↔ MainVC P A' s invs cuts := by
  unfold MainVC; rw [h]

/-! ## Assembly -/

/-- **Assembly (vcgen)**: every entry of `T` proved in the library
    program `L` (each with its own invariants and cuts), `main` proved in
    the driver `P`, `P` extending `L`'s table with the same global slots,
    and every entry of `T` a procedure of `L`, give the whole-program
    task statement. -/
theorem programProvable_of_procs {L P : Program} {T : List (PName × Contract)} {s : Spec}
    (hsub : ∀ q proc, L.table q = some proc → P.table q = some proc)
    (hU : globalSlots L = globalSlots P)
    (hdef : ∀ p c, specOf T p = some c → (L.table p).isSome = true)
    (hprocs : ∀ p c, specOf T p = some c → ∃ invs cuts,
      ProcVC L.table (globalSlots L) (tableAnnots T) p { spec := c, invs := invs, cuts := cuts })
    (hmain : ∃ invs cuts, MainVC P (tableAnnots T) s invs cuts) : ProgramProvable s P := by
  have hex : ∀ p, ∃ ic : List Inv × List (Option Inv), ∀ c, specOf T p = some c →
      ProcVC L.table (globalSlots L) (tableAnnots T) p { spec := c, invs := ic.1, cuts := ic.2 } := by
    intro p
    cases hc : specOf T p with
    | none => exact ⟨([], []), fun _ h => nomatch h⟩
    | some c =>
        obtain ⟨invs, cuts, h⟩ := hprocs p c hc
        exact ⟨(invs, cuts), fun c' h' => by cases h'; exact h⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
  obtain ⟨invs, cuts, hm⟩ := hmain
  refine ⟨withInvs T f, invs, cuts, ?_, (mainVC_congr (annContracts_withInvs _ T f)).mpr hm⟩
  rintro ⟨p, a⟩ _ hfind
  simp only [withInvs] at hfind
  rw [findAnn_map T (fun q c => { spec := c, invs := (f q).1, cuts := (f q).2 })] at hfind
  cases hc : specOf T p with
  | none => rw [hc] at hfind; cases hfind
  | some c =>
      rw [hc] at hfind
      cases hfind
      have h₂ := procVC_ext hsub (hdef p c hc) (hf p c hc)
      rw [hU] at h₂
      exact (procVC_congr (annContracts_withInvs _ T f)).mpr h₂

/-- `programProvable_of_procs` with the procedures given as one
    conjunction over `T` (`ForallSpecs`), as the assembly tests state
    them. -/
theorem programProvable_of_forall {L P : Program} {T : List (PName × Contract)} {s : Spec}
    (hsub : ∀ q proc, L.table q = some proc → P.table q = some proc)
    (hU : globalSlots L = globalSlots P)
    (hdef : ForallSpecs (fun p _ => (L.table p).isSome = true) T)
    (hprocs : ForallSpecs (fun p c => ∃ invs cuts,
      ProcVC L.table (globalSlots L) (tableAnnots T) p { spec := c, invs := invs, cuts := cuts }) T)
    (hmain : ∃ invs cuts, MainVC P (tableAnnots T) s invs cuts) : ProgramProvable s P :=
  programProvable_of_procs hsub hU hdef.specOf hprocs.specOf hmain

end LHL.Assembly.Vcgen
