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
  From a wp derivation to vcgen annotations whose conditions hold
  (untrusted; outside every arm scope: no task template imports it).

  The per-procedure vcgen tasks check calls against
  `annContracts F (tableAnnots T)`, which is `specContracts F T`
  (`annContracts_tableAnnots`: every entry of `tableAnnots` keeps the
  arity check), the table of the wp tasks.  So a wp derivation and the
  vcgen conditions are about the same calls, and only the loops need
  annotations.  The invariant of a loop is its wp derivation itself
  (`wpAnn`): `fun σ₀ σ => WpD F Γ (.whileDo b c) (Q σ₀) σ`, where
  `Q σ₀` is what must hold after the loop, computed backwards through the
  body as in the relative-completeness proof of the vcgen method
  (`wkAnn`, `LHL/Vcgen/VcgenSoundAndComplete.lean`, with `WpD` in place of
  `Safe`); `vc_complete_wp` is that proof's `vc_complete` redone on a
  derivation.

  An invariant sees the body's entry state `σ₀`, not the call's initial
  state `i`, and two initial states may give one entry state (a
  parameter list with a repeated name).  So the postcondition of a
  procedure's body is taken as `fun σ₀ e => ∀ i ↦ σ₀, s.post i e` (over
  every admitted `i` whose entry state is `σ₀`), derived from the wp
  derivations of all those `i` at once by the conjunction rule for a
  nonempty family (`WpD.conj_all`).

  * `annContracts_tableAnnots`.
  * `WpD.conj_all`: conjunction of a nonempty family of derivations.
  * `wpAnn`, `vc_complete_wp`.
  * `procVC_of_procWp`: `ProcWp (specContracts F T) s F p →
    ∃ invs cuts, ProcVC F U (tableAnnots T) p { spec := s, invs, cuts }`,
    for any `U` of global slots (`globalSlots L` in the templates).
  * `mainVC_of_programWp`: `ProgramWp (specContracts P.table T) s P →
    ∃ invs cuts, MainVC P (tableAnnots T) s invs cuts`.
-/

import LHL.WP.WPHelpers
import LHL.Vcgen.VcgenSoundAndComplete

namespace LHL.Relative

open LHL LHL.WP LHL.Vcgen

/-! ## The tables -/

theorem findAnn_tableAnnots (T : List (PName × Contract)) (p : PName) :
    findAnn (tableAnnots T) p = (specOf T p).map fun s => ({ spec := s } : ProcAnn) := by
  induction T with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨p', s⟩ := hd
      simp only [tableAnnots, List.map_cons, findAnn, specOf] at ih ⊢
      by_cases h : p' = p <;> simp [h, ih]

/-- The vcgen tasks' call table is the wp tasks' table. -/
theorem annContracts_tableAnnots (F : ProcTable) (T : List (PName × Contract)) :
    annContracts F (tableAnnots T) = specContracts F T := by
  funext p
  unfold annContracts specContracts
  rw [findAnn_tableAnnots]
  cases specOf T p <;> rfl

variable {F : ProcTable} {Γ : Contracts}

/-! ## Conjunction of a nonempty family -/

/-- **Conjunction** of a nonempty family of derivations about one command
    from one state.  (Nonempty: an empty family would conclude a
    derivation toward `True`, which still asks for safety.) -/
theorem WpD.conj_all {ι : Type} [hne : Nonempty ι] : ∀ (c : Cmd) {Q : ι → Exit → Prop}
    {σ : State}, (∀ j, WpD F Γ c (Q j) σ) → WpD F Γ c (fun e => ∀ j, Q j e) σ := by
  obtain ⟨j₀⟩ := hne
  intro c
  induction c with
  | skip =>
      intro Q σ h
      exact .skip fun j => by cases h j with | skip hq => exact hq
  | lassign x e =>
      intro Q σ h
      cases h j₀ with
      | lassign he _ =>
          exact .lassign he fun j => by
            cases h j with
            | lassign he' hq => rw [he] at he'; cases he'; exact hq
  | gassign gx e =>
      intro Q σ h
      cases h j₀ with
      | gassign he _ =>
          exact .gassign he fun j => by
            cases h j with
            | gassign he' hq => rw [he] at he'; cases he'; exact hq
  | store ga idx val =>
      intro Q σ h
      cases h j₀ with
      | store hi hv h0 hlt _ =>
          exact .store hi hv h0 hlt fun j => by
            cases h j with
            | store hi' hv' _ _ hq =>
                rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'; exact hq
  | havocL x =>
      intro Q σ h
      exact .havocL fun v j => by cases h j with | havocL hq => exact hq v
  | havocG gx =>
      intro Q σ h
      exact .havocG fun v j => by cases h j with | havocG hq => exact hq v
  | assert b =>
      intro Q σ h
      cases h j₀ with
      | assert hb _ =>
          exact .assert hb fun j => by cases h j with | assert _ hq => exact hq
  | assume b =>
      intro Q σ h
      cases h j₀ with
      | assume_true hb _ =>
          exact .assume_true hb fun j => by
            cases h j with
            | assume_true _ hq => exact hq
            | assume_false hb' => rw [hb] at hb'; cases hb'
      | assume_false hb => exact .assume_false hb
  | ret =>
      intro Q σ h
      exact .ret fun j => by cases h j with | ret hq => exact hq
  | retv e =>
      intro Q σ h
      cases h j₀ with
      | retv he _ =>
          exact .retv he fun j => by
            cases h j with
            | retv he' hq => rw [he] at he'; cases he'; exact hq
  | call p args =>
      intro Q σ h
      cases h j₀ with
      | call ha hp hpre _ =>
          exact .call ha hp hpre fun e he j => by
            cases h j with
            | call ha' _ _ hpost => rw [ha] at ha'; cases ha'; exact hpost e he
  | lcall x p args =>
      intro Q σ h
      cases h j₀ with
      | lcall ha hp hpre hpost₀ =>
          refine .lcall ha hp hpre fun e he => ?_
          obtain ⟨v, hv, -⟩ := hpost₀ e he
          refine ⟨v, hv, fun j => ?_⟩
          cases h j with
          | lcall ha' _ _ hpost =>
              rw [ha] at ha'; cases ha'
              obtain ⟨v', hv', hq⟩ := hpost e he
              rw [hv] at hv'; cases hv'; exact hq
  | seq c₁ c₂ ih₁ ih₂ =>
      intro Q σ h
      refine .seq (fun τ => ∀ j, WpD F Γ c₂ (Q j) τ)
        ((ih₁ (Q := fun j => onOk (fun τ => WpD F Γ c₂ (Q j) τ) (Q j)) fun j => ?_).conseq ?_)
        fun τ hτ => ih₂ hτ
      · cases h j with
        | seq M d₁ d₂ =>
            refine d₁.conseq fun e he => ?_
            cases e with
            | ok τ => exact d₂ τ he
            | ret mv τ => exact he
      · intro e he
        cases e with
        | ok τ => exact fun j => he j
        | ret mv τ => exact fun j => he j
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro Q σ h
      cases h j₀ with
      | ite_true hb _ =>
          exact .ite_true hb (ih₁ fun j => by
            cases h j with
            | ite_true _ d => exact d
            | ite_false hb' _ => rw [hb] at hb'; cases hb')
      | ite_false hb _ =>
          exact .ite_false hb (ih₂ fun j => by
            cases h j with
            | ite_true hb' _ => rw [hb] at hb'; cases hb'
            | ite_false _ d => exact d)
  | whileDo b c ih =>
      intro Q σ h
      refine .whileDo (fun τ => ∀ j, WpD F Γ (.whileDo b c) (Q j) τ) h
        (fun τ hτ => ?_) (fun τ hτ hb => ?_) (fun τ hτ hb j => ?_)
      · cases hτ j₀ with
        | whileDo I hI hg _ _ => exact hg τ hI
      · refine (ih (Q := fun j => onOk (fun τ => WpD F Γ (.whileDo b c) (Q j) τ) (Q j))
          fun j => ?_).conseq fun e he => ?_
        · cases hτ j with
          | whileDo I hI hg hbody hexit =>
              refine (hbody τ hI hb).conseq fun e he => ?_
              cases e with
              | ok τ' => exact .whileDo I he hg hbody hexit
              | ret mv τ' => exact he
        · cases e with
          | ok τ' => exact fun j => he j
          | ret mv τ' => exact fun j => he j
      · cases hτ j with
        | whileDo I hI _ _ hexit => exact hexit τ hI hb

/-! ## The annotation of a derivation -/

/-- The annotation read off a derivation of `c` toward `Q σ₀` (a
    postcondition that may depend on the body's entry state `σ₀`): each
    loop's invariant is "the loop, from here, derives what must hold
    after it". -/
def wpAnn (F : ProcTable) (Γ : Contracts) : Cmd → (State → Exit → Prop) → ACmd
  | .skip, _ => .skip
  | .lassign x e, _ => .lassign x e
  | .gassign gx e, _ => .gassign gx e
  | .store ga idx val, _ => .store ga idx val
  | .havocL x, _ => .havocL x
  | .havocG gx, _ => .havocG gx
  | .assert b, _ => .assert b
  | .assume b, _ => .assume b
  | .ret, _ => .ret
  | .retv e, _ => .retv e
  | .call p args, _ => .call p args
  | .lcall x p args, _ => .lcall x p args
  | .seq c₁ c₂, Q =>
      .seq (wpAnn F Γ c₁ fun σ₀ => onExit (fun σ => WpD F Γ c₂ (Q σ₀) σ) (Q σ₀))
        (wpAnn F Γ c₂ Q)
  | .ite b c₁ c₂, Q => .ite b (wpAnn F Γ c₁ Q) (wpAnn F Γ c₂ Q) none
  | .whileDo b c, Q =>
      .whileDo (fun σ₀ σ => WpD F Γ (.whileDo b c) (Q σ₀) σ) b
        (wpAnn F Γ c fun σ₀ => onExit (fun σ => WpD F Γ (.whileDo b c) (Q σ₀) σ) (Q σ₀))

theorem wpAnn_erase (F : ProcTable) (Γ : Contracts) : ∀ (c : Cmd) (Q : State → Exit → Prop),
    (wpAnn F Γ c Q).erase = c
  | .skip, _ | .lassign .., _ | .gassign .., _ | .store .., _ | .havocL _, _
  | .havocG _, _ | .assert _, _ | .assume _, _ | .ret, _ | .retv _, _
  | .call .., _ | .lcall .., _ => rfl
  | .seq c₁ c₂, Q => by
      simp only [wpAnn, ACmd.erase, wpAnn_erase F Γ c₁, wpAnn_erase F Γ c₂]
  | .ite _ c₁ c₂, Q => by
      simp only [wpAnn, ACmd.erase, wpAnn_erase F Γ c₁, wpAnn_erase F Γ c₂]
  | .whileDo _ c, Q => by simp only [wpAnn, ACmd.erase, wpAnn_erase F Γ c]

theorem wpAnn_cutFree (F : ProcTable) (Γ : Contracts) : ∀ (c : Cmd) (Q : State → Exit → Prop),
    (wpAnn F Γ c Q).CutFree
  | .skip, _ | .lassign .., _ | .gassign .., _ | .store .., _ | .havocL _, _
  | .havocG _, _ | .assert _, _ | .assume _, _ | .ret, _ | .retv _, _
  | .call .., _ | .lcall .., _ => trivial
  | .seq c₁ c₂, _ => ⟨wpAnn_cutFree F Γ c₁ _, wpAnn_cutFree F Γ c₂ _⟩
  | .ite _ c₁ c₂, _ => ⟨rfl, wpAnn_cutFree F Γ c₁ _, wpAnn_cutFree F Γ c₂ _⟩
  | .whileDo _ c, _ => wpAnn_cutFree F Γ c _

/-- The annotation, as the invariant and cut lists of the templates. -/
theorem annot_wpAnn (F : ProcTable) (Γ : Contracts) (c : Cmd) (Q : State → Exit → Prop) :
    annot c (wpAnn F Γ c Q).invs (wpAnn F Γ c Q).cuts = wpAnn F Γ c Q := by
  have h := ACmd.annot_invs (wpAnn F Γ c Q)
  rwa [wpAnn_erase] at h

/-- **A derivation gives the conditions of its annotation**, under the
    same tables (`vc_complete` with `WpD` in place of `Safe`). -/
theorem vc_complete_wp {U V : List Slot} (hU : ∀ s ∈ U, s.isGlobal = true) :
    ∀ (c : Cmd) (Q : State → Exit → Prop) (σ₀ σ : State),
      WpD F Γ c (Q σ₀) σ → vc F Γ U V σ₀ (wpAnn F Γ c Q) (Q σ₀) σ := by
  intro c
  induction c with
  | skip => intro Q σ₀ σ h; cases h with | skip hq => exact hq
  | lassign x e =>
      intro Q σ₀ σ h
      cases h with
      | lassign he hq => simp only [wpAnn, vc, he, OkThen]; exact hq
  | gassign gx e =>
      intro Q σ₀ σ h
      cases h with
      | gassign he hq => simp only [wpAnn, vc, he, OkThen]; exact hq
  | store ga idx val =>
      intro Q σ₀ σ h
      cases h with
      | store hi hv h0 hlt hq => simp only [wpAnn, vc, hi, hv, OkThen]; exact ⟨⟨h0, hlt⟩, hq⟩
  | havocL x => intro Q σ₀ σ h; cases h with | havocL hq => exact hq
  | havocG gx => intro Q σ₀ σ h; cases h with | havocG hq => exact hq
  | assert b =>
      intro Q σ₀ σ h
      cases h with
      | assert hb hq => simp only [wpAnn, vc, hb, OkThen]; exact ⟨trivial, hq⟩
  | assume b =>
      intro Q σ₀ σ h
      cases h with
      | assume_true hb hq => simp only [wpAnn, vc, hb, OkThen]; exact fun _ => hq
      | assume_false hb => simp only [wpAnn, vc, hb, OkThen]; exact fun h => nomatch h
  | ret => intro Q σ₀ σ h; cases h with | ret hq => exact hq
  | retv e =>
      intro Q σ₀ σ h
      cases h with
      | retv he hq => simp only [wpAnn, vc, he, OkThen]; exact hq
  | call p args =>
      intro Q σ₀ σ h
      cases h with
      | call ha hp hpre hpost =>
          simp only [wpAnn, vc, ha, OkThen]
          exact ⟨by simp [Lbl, hp], hpre, hpost⟩
  | lcall x p args =>
      intro Q σ₀ σ h
      cases h with
      | lcall ha hp hpre hpost =>
          simp only [wpAnn, vc, ha, OkThen]
          exact ⟨by simp [Lbl, hp], hpre, fun e he => retThen_iff.2 (hpost e he)⟩
  | seq c₁ c₂ ih₁ ih₂ =>
      intro Q σ₀ σ h
      simp only [wpAnn, vc]
      cases h with
      | seq M d₁ d₂ =>
          have h₁ : WpD F Γ c₁ (onExit (fun σ' => WpD F Γ c₂ (Q σ₀) σ') (Q σ₀)) σ := by
            refine d₁.conseq fun e he => ?_
            cases e with
            | ok τ => exact d₂ τ he
            | ret mv τ => exact he
          exact vc_mono _ (onExit_mono (fun σ' hs => ih₂ Q σ₀ σ' hs) (fun _ x => x))
            (ih₁ _ σ₀ σ h₁)
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro Q σ₀ σ h
      simp only [wpAnn, vc]
      cases h with
      | ite_true hb d =>
          rw [hb]
          exact ⟨fun _ => ih₁ Q σ₀ σ d, fun h => nomatch h⟩
      | ite_false hb d =>
          rw [hb]
          exact ⟨fun h => (nomatch h), fun _ => ih₂ Q σ₀ σ d⟩
  | whileDo b c ih =>
      intro Q σ₀ σ h
      simp only [wpAnn, vc]
      refine ⟨h, fun σ' hs hf => ?_⟩
      cases hs with
      | whileDo I hI hg hbody hexit =>
          obtain ⟨bv, hb⟩ := hg σ' hI
          rw [hb]
          cases bv with
          | false =>
              exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => hexit σ' hI hb⟩
          | true =>
              refine ⟨fun _ => ?_, fun h => nomatch h⟩
              have hbody' : WpD F Γ c
                  (onExit (fun τ => WpD F Γ (.whileDo b c) (Q σ₀) τ) (Q σ₀)) σ' := by
                refine (hbody σ' hI hb).conseq fun e he => ?_
                cases e with
                | ok τ => exact .whileDo I he hg hbody hexit
                | ret mv τ => exact he
              -- the body's conditions, then the loop's frame on every state
              -- they lead to (`rel_frame`)
              have hc := ih (fun σ₀ => onExit (fun τ => WpD F Γ (.whileDo b c) (Q σ₀) τ) (Q σ₀))
                σ₀ σ' hbody'
              obtain ⟨h1, h2⟩ := (vc_decomp Ix.zero _ _ _ σ').1 hc
              exact (vc_decomp Ix.zero _ _ _ σ').2
                ⟨h1, fun σ'' hr => ⟨h2 σ'' hr, Frame.trans hf (rel_frame hU hr)⟩⟩

/-! ## The task statements -/

/-- **wp → vcgen, per procedure.**  The wp statement of `p` under the
    fixed table `specContracts F T` gives the vcgen statement: loop
    invariants (and no cut) with which `p`'s body meets its conditions,
    calls checked against `annContracts F (tableAnnots T)`.  `U` is any
    list of global slots (the templates use `globalSlots L`). -/
theorem procVC_of_procWp {T : List (PName × Contract)} {s : Contract} {p : PName}
    {U : List Slot} (hU : ∀ x ∈ U, x.isGlobal = true)
    (h : ProcWp (specContracts F T) s F p) :
    ∃ invs cuts, ProcVC F U (tableAnnots T) p { spec := s, invs := invs, cuts := cuts } := by
  obtain ⟨proc, hp, hd⟩ := h
  -- the body's postcondition, as a function of its entry state
  let Qp : State → Exit → Prop := fun σ₀ e =>
    ∀ j : {i : InitialState // σ₀ = calleeEntry i.1 proc i.2 ∧
        i.2.length = proc.params.length ∧ s.pre i}, s.post j.1 e
  refine ⟨(wpAnn F (specContracts F T) proc.body Qp).invs,
    (wpAnn F (specContracts F T) proc.body Qp).cuts, ?_⟩
  intro proc' hp' i hpre harity
  rw [hp] at hp'; cases hp'
  have hlen : i.2.length = proc.params.length := harity rfl
  simp only [InProc]
  rw [annContracts_tableAnnots, annot_wpAnn]
  refine vcj_complete _ _ (wpAnn_cutFree _ _ _ _) _ _ _ ((vc_congr (onExit_self _)).2 ?_)
  have : Nonempty {j : InitialState // calleeEntry i.1 proc i.2 = calleeEntry j.1 proc j.2 ∧
      j.2.length = proc.params.length ∧ s.pre j} := ⟨⟨i, rfl, hlen, hpre⟩⟩
  have hw : WpD F (specContracts F T) proc.body (Qp (calleeEntry i.1 proc i.2))
      (calleeEntry i.1 proc i.2) :=
    WpD.conj_all proc.body fun j => by
      have hj := hd j.1 j.2.2.1 j.2.2.2
      rw [← j.2.1] at hj
      exact hj
  exact vc_mono _ (fun e he => he ⟨i, rfl, hlen, hpre⟩)
    (vc_complete_wp hU proc.body Qp _ _ hw)

/-- **wp → vcgen, for `main`.**  The wp statement of a driver under the
    fixed table `specContracts P.table T` gives invariants (and no cut)
    with which `main`'s body meets its conditions. -/
theorem mainVC_of_programWp {T : List (PName × Contract)} {s : Spec} {P : Program}
    (h : ProgramWp (specContracts P.table T) s P) :
    ∃ invs cuts, MainVC P (tableAnnots T) s invs cuts := by
  obtain ⟨proc, hp, hd⟩ := h
  refine ⟨(wpAnn P.table (specContracts P.table T) proc.body s.post).invs,
    (wpAnn P.table (specContracts P.table T) proc.body s.post).cuts, proc, hp,
    fun σ₀ hentry hpre => ?_⟩
  rw [annContracts_tableAnnots, annot_wpAnn]
  exact vcj_complete _ _ (wpAnn_cutFree _ _ _ _) _ _ _ ((vc_congr (onExit_self _)).2
    (vc_complete_wp (globalSlots_global P) proc.body s.post σ₀ σ₀ (hd σ₀ hentry hpre)))

end LHL.Relative
