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
  Parallel quicksort in rely-guarantee: `partition`'s contract and the
  proof of its body.

  `partSpec L H A`, for `partition(L, H)` with `0 ≤ L < H < |A|`: under
  the rely `Keep L H`, guaranteeing `Allow L H`, from the model of
  `[L, H]` equal to `A` (`ParallelQuickSortRG/Model.lean`), the body
  returns a place `p` around which the model is partitioned (`PP`).  The
  body is proved once, for every range and under the one table of the
  program; `main` and `quicksort` call it through the table.

  The invariants are the release's sequential ones
  (`refs/textbook/wp/quickSortRec.lean`, `qs_inner`) and Leanified's
  (`ParallelQuickSortIterRG.lean`, `QInv`), over the locals and the model:
  every assertion is a `PA`, stable by `PA_stable`, so what is left is the
  sequential proof.
-/
import LHLConc.Programs.ParallelQuickSortRG.Model

namespace LHL.Conc.Programs.ParallelQuickSort.RGProof

open LHL LHL.Conc LHL.Conc.RG LHL.Lib

/-! ## Statements over `PA` assertions

The rules of `RG/Rules.lean` for a procedure working on `[L, H]`, its
assertions over its locals and its model. -/

section Rules

variable {F : ProcTable} {Γ : RGTable Unit} {L H : Int} {A : List Int}
  {Φ Ψ : (Var → Int) → List Int → Prop} {R : Option Int → GAssn Unit}

theorem t_lassign {x : Var} {e : Expr}
    (h : ∀ σ, PA L H A Φ () σ → ∃ v, evalExpr e σ = .ok v ∧ Ψ (upd σ.loc x v) (Mo L H A σ.glob)) :
    Triple F Γ (Keep L H) (Allow L H) (PA L H A Φ) (.basic (.lassign x e)) (PA L H A Ψ) R :=
  Triple.lassign (PA_stable (Act.le_refl _)) fun g σ hp => by
    cases g
    obtain ⟨v, hv, hq⟩ := h σ hp
    exact ⟨v, hv, (), Guar.updLocal, hq⟩

theorem t_store {idx val : Expr}
    (h : ∀ σ, PA L H A Φ () σ → ∃ i v, evalExpr idx σ = .ok i ∧ evalExpr val σ = .ok v ∧
      0 ≤ i ∧ L ≤ i ∧ i ≤ H ∧ i.toNat < (Mo L H A σ.glob).length ∧
      Ψ σ.loc ((Mo L H A σ.glob).set i.toNat v)) :
    Triple F Γ (Keep L H) (Allow L H) (PA L H A Φ) (.basic (.store a idx val)) (PA L H A Ψ) R :=
  Triple.store (PA_stable (Act.le_refl _)) fun g σ hp => by
    cases g
    obtain ⟨i, v, hi, hv, h0, h1, h2, hl, hq⟩ := h σ hp
    refine ⟨i, v, hi, hv, h0, by simpa using hl, (), Guar.store_allow h0 h1 h2, ?_⟩
    show Ψ σ.loc (Mo L H A _)
    rw [Mo_store h0 h1 h2]
    exact hq

end Rules

/-! ## The partition's invariants -/

section Partition

variable (L H : Int) (A : List Int)

/-- The parameters. -/
def Base (ℓ : Var → Int) : Prop := ℓ "lo" = L ∧ ℓ "hi" = H

/-- Lomuto's loop invariant: `[L, i]` at most the pivot, `(i, j)` above
    it, nothing outside `[L, H)` moved, a permutation of `A`. -/
def QInv (piv i j : Int) (M : List Int) : Prop :=
  piv = El A H ∧ L - 1 ≤ i ∧ i < j ∧ L ≤ j ∧ j ≤ H ∧
    (∀ k, L ≤ k → k ≤ i → El M k ≤ piv) ∧
    (∀ k, i < k → k < j → piv < El M k) ∧
    (∀ k, 0 ≤ k → (k < L ∨ H ≤ k) → El M k = El A k) ∧
    M.Perm A ∧ M.length = A.length

theorem qinv_init (h1 : L < H) : QInv L H A (El A H) (L - 1) L A :=
  ⟨rfl, by omega, by omega, by omega, by omega, fun k _ _ => by omega,
    fun k _ _ => by omega, fun _ _ _ => rfl, List.Perm.refl _, rfl⟩

variable {L H A}

/-- `a[j] ≤ piv`: swapped down to `a[i]`, `i` raised first. -/
theorem qinv_swap {piv i j : Int} {M : List Int} (hL0 : 0 ≤ L) (hHl : H < A.length)
    (h : QInv L H A piv (i - 1) j M) (hj : j < H) (hle : El M j ≤ piv) :
    QInv L H A piv i (j + 1) ((M.set i.toNat (El M j)).set j.toNat (El M i)) := by
  obtain ⟨e4, e5, e6, e7, e8, z1, z2, out, hp, hl⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := swap_facts (M := M) (i := i) (j := j) (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨e4, by omega, by omega, by omega, by omega, ?_, ?_, ?_, g2.trans hp, by rw [g1, hl]⟩
  · intro k hk1 hk2
    by_cases hc : k = i
    · rw [hc, g3]; exact hle
    · rw [g5 k (by omega) hc (by omega)]; exact z1 k hk1 (by omega)
  · intro k hk1 hk2
    by_cases hc : k = j
    · rw [hc, g4]; exact z2 i (by omega) (by omega)
    · rw [g5 k (by omega) (by omega) hc]; exact z2 k (by omega) (by omega)
  · intro k hk0 hk
    rw [g5 k hk0 (by omega) (by omega)]; exact out k hk0 hk

/-- `a[j] > piv`: nothing moves. -/
theorem qinv_skip {piv i j : Int} {M : List Int} (h : QInv L H A piv i j M) (hgt : ¬ El M j ≤ piv) :
    j < H → QInv L H A piv i (j + 1) M := by
  intro hj
  obtain ⟨e4, e5, e6, e7, e8, z1, z2, out, hp, hl⟩ := h
  refine ⟨e4, e5, by omega, by omega, by omega, z1, ?_, out, hp, hl⟩
  intro k hk1 hk2
  by_cases hc : k = j
  · rw [hc]; omega
  · exact z2 k hk1 (by omega)

/-- The pivot swapped into `a[i + 1]`: partitioned around `i + 1`. -/
theorem pp_final {piv i : Int} {M : List Int} (hL0 : 0 ≤ L) (hHl : H < A.length)
    (h : QInv L H A piv i H M) :
    PP L H A (i + 1) ((M.set (i + 1).toNat piv).set H.toNat (El M (i + 1))) := by
  obtain ⟨e4, e5, e6, e7, e8, z1, z2, out, hp, hl⟩ := h
  have hpiv : piv = El M H := by rw [out H (by omega) (.inr (Int.le_refl _))]; exact e4
  rw [hpiv]
  obtain ⟨g1, g2, g3, g4, g5⟩ := swap_facts (M := M) (i := i + 1) (j := H) (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨by omega, by omega, ⟨by rw [g1, hl], ?_⟩, g2.trans hp, ?_, ?_⟩
  · intro k hk0 hk
    rw [g5 k hk0 (by omega) (by omega)]; exact out k hk0 (by omega)
  · intro k hk1 hk2
    rw [g3, g5 k (by omega) (by omega) (by omega)]
    have := z1 k hk1 (by omega)
    omega
  · intro k hk1 hk2
    rw [g3]
    by_cases hc : k = H
    · rw [hc, g4]
      have := z2 (i + 1) (by omega) (by omega)
      omega
    · rw [g5 k (by omega) (by omega) hc]
      have := z2 k (by omega) (by omega)
      omega

variable (L H A)

/-! ### The assertions, over the locals `ℓ` and the model `M` -/

def pPre (ℓ : Var → Int) (M : List Int) : Prop := Base L H ℓ ∧ M = A
def pPiv (ℓ : Var → Int) (M : List Int) : Prop := pPre L H A ℓ M ∧ ℓ "piv" = El A H
def pI (ℓ : Var → Int) (M : List Int) : Prop := pPiv L H A ℓ M ∧ ℓ "i" = L - 1
def qI (ℓ : Var → Int) (M : List Int) : Prop :=
  Base L H ℓ ∧ QInv L H A (ℓ "piv") (ℓ "i") (ℓ "j") M
def qBody (ℓ : Var → Int) (M : List Int) : Prop := qI L H A ℓ M ∧ ℓ "j" < H
def qExit (ℓ : Var → Int) (M : List Int) : Prop := qI L H A ℓ M ∧ ¬ ℓ "j" < H
def qV (ℓ : Var → Int) (M : List Int) : Prop := qBody L H A ℓ M ∧ ℓ "v" = El M (ℓ "j")
def qLe (ℓ : Var → Int) (M : List Int) : Prop := qV L H A ℓ M ∧ ℓ "v" ≤ ℓ "piv"
def qGt (ℓ : Var → Int) (M : List Int) : Prop := qV L H A ℓ M ∧ ¬ ℓ "v" ≤ ℓ "piv"
/-- After `i := i + 1`. -/
def qInc (ℓ : Var → Int) (M : List Int) : Prop :=
  Base L H ℓ ∧ QInv L H A (ℓ "piv") (ℓ "i" - 1) (ℓ "j") M ∧ ℓ "j" < H ∧
    ℓ "v" = El M (ℓ "j") ∧ ℓ "v" ≤ ℓ "piv"
def qT (ℓ : Var → Int) (M : List Int) : Prop := qInc L H A ℓ M ∧ ℓ "t" = El M (ℓ "i")
/-- After `a[i] := v`, `M1` the model before it. -/
def qW (ℓ : Var → Int) (M : List Int) : Prop :=
  ∃ M1, qT L H A ℓ M1 ∧ M = M1.set (ℓ "i").toNat (ℓ "v")
/-- Before `j := j + 1`. -/
def qJ (ℓ : Var → Int) (M : List Int) : Prop :=
  Base L H ℓ ∧ QInv L H A (ℓ "piv") (ℓ "i") (ℓ "j" + 1) M
/-- After the loop, `t := a[i + 1]`. -/
def qT1 (ℓ : Var → Int) (M : List Int) : Prop := qExit L H A ℓ M ∧ ℓ "t" = El M (ℓ "i" + 1)
/-- After `a[i + 1] := piv`. -/
def qT2 (ℓ : Var → Int) (M : List Int) : Prop :=
  ∃ M1, qT1 L H A ℓ M1 ∧ M = M1.set (ℓ "i" + 1).toNat (ℓ "piv")
/-- After `a[hi] := t`: partitioned around `i + 1`. -/
def qT3 (ℓ : Var → Int) (M : List Int) : Prop := PP L H A (ℓ "i" + 1) M

end Partition

/-! ## The contract -/

/-- `partition(L, H)`: from the model of `[L, H]` equal to `A`, returns
    a place around which the model is partitioned; never falls off its
    end. -/
def partSpec (L H : Int) (A : List Int) : BodySpec Unit where
  rely := Keep L H
  guar := Allow L H
  pre := PA L H A fun ℓ M => (ℓ "lo" = L ∧ ℓ "hi" = H ∧ M = A) ∧ 0 ≤ L ∧ L < H ∧ H < A.length
  post := fun mv => PA L H A fun _ M => ∃ v, mv = some v ∧ PP L H A v M

theorem partSpec_post_stable {L H : Int} {A : List Int} (mv : Option Int) :
    Stable (partSpec L H A).rely ((partSpec L H A).post mv) :=
  by dsimp only [partSpec]; exact PA_stable (Act.le_refl _)

/-! ## The body -/

section PartitionProof

variable {Γ : RGTable Unit} {L H : Int} {A : List Int}

local macro "loc_simp" : tactic =>
  `(tactic| simp only [upd, Var.mk.injEq, String.reduceEq, ite_true, ite_false] at *)

theorem eval_lo_hi {σ : State} :
    evalExpr (V "lo") σ = .ok (σ.loc "lo") ∧ evalExpr (V "hi") σ = .ok (σ.loc "hi") :=
  ⟨rfl, rfl⟩

/-- The Lomuto loop's body. -/
theorem partLoopBody_rg (hL0 : 0 ≤ L) (hHl : H < A.length) :
    Triple program.table Γ (Keep L H) (Allow L H) (PA L H A (qBody L H A))
      (CMD (("v" ::= LHL.A "a" (V "j")) ;;
        (WHEN (V "v" <=? V "piv") (
          "i" ::= V "i" + 1 ;;
          "t" ::= LHL.A "a" (V "i") ;;
          "a"⟦V "i"⟧ ::= V "v" ;;
          "a"⟦V "j"⟧ ::= V "t") ;;
        "j" ::= V "j" + 1)))
      (PA L H A (qI L H A)) (fun _ => PA L H A fun _ _ => False) := by
  have st : ∀ {Φ}, Stable (Keep L H) (PA L H A Φ) := PA_stable (Act.le_refl _)
  have hlen : ∀ σ : State, (σ.glob.arrs a).length = (Mo L H A σ.glob).length := fun σ => by simp
  refine Triple.seq (M := PA L H A (qV L H A)) ?_ ?_
  · -- v := a[j]
    refine t_lassign fun σ ⟨⟨hb, hq⟩, hj⟩ => ?_
    have hq' := hq
    obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
    refine ⟨_, eval_read (L := L) (H := H) (A := A) (idx := V "j") rfl (by omega)
      (by rw [hlen, hl]; omega) (by omega) (by omega), ?_⟩
    simp only [qV, qBody, qI, Base, QInv] at *
    loc_simp
    exact ⟨⟨⟨hb, hq⟩, hj⟩, trivial⟩
  refine Triple.seq (M := PA L H A (qJ L H A)) ?_ ?_
  · refine Triple.ite (P₁ := PA L H A (qLe L H A)) (P₂ := PA L H A (qGt L H A)) st ?_ ?_ ?_
    · intro g σ hq
      refine ⟨_, rfl, fun hv => ⟨hq, ?_⟩, fun hv => ⟨hq, ?_⟩⟩
      · simpa [IntCmpOp.apply] using hv
      · simpa [IntCmpOp.apply] using hv
    · -- i := i + 1; t := a[i]; a[i] := v; a[j] := t
      refine Triple.seq (M := PA L H A (qInc L H A)) ?_ ?_
      · refine t_lassign fun σ ⟨⟨⟨⟨hb, hq⟩, hj⟩, hv⟩, hle⟩ => ⟨_, rfl, ?_⟩
        simp only [qInc, Base, QInv] at *
        loc_simp
        refine ⟨hb, ?_, hj, hv, hle⟩
        simpa using hq
      refine Triple.seq (M := PA L H A (qT L H A)) ?_ ?_
      · refine t_lassign fun σ ⟨hb, hq, hj, hv, hle⟩ => ?_
        have hq' := hq
        obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
        refine ⟨_, eval_read (L := L) (H := H) (A := A) (idx := V "i") rfl (by omega)
          (by rw [hlen, hl]; omega) (by omega) (by omega), ?_⟩
        simp only [qT, qInc, Base, QInv] at *
        loc_simp
        exact ⟨⟨hb, hq, hj, hv, hle⟩, trivial⟩
      refine Triple.seq (M := PA L H A (qW L H A)) ?_ ?_
      · refine t_store fun σ hp => ?_
        obtain ⟨⟨hb, hq, hj, hv, hle⟩, ht⟩ := hp
        have hq' := hq
        obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
        exact ⟨σ.loc "i", σ.loc "v", rfl, rfl, by omega, by omega, by omega, by rw [hl]; omega,
          Mo L H A σ.glob, ⟨⟨hb, hq, hj, hv, hle⟩, ht⟩, rfl⟩
      · refine t_store fun σ hp => ?_
        obtain ⟨M1, ⟨⟨hb, hq, hj, hv, hle⟩, ht⟩, hM⟩ := hp
        have hq' := hq
        obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
        have hlenM : (Mo L H A σ.glob).length = M1.length := by rw [hM]; simp
        refine ⟨σ.loc "j", σ.loc "t", rfl, rfl, by omega, by omega, by omega,
          by rw [hlenM, hl]; omega, ?_⟩
        show qJ L H A _ _
        rw [hM, hv, ht]
        exact ⟨hb, qinv_swap hL0 hHl hq hj (hv ▸ hle)⟩
    · -- skip
      refine Triple.skip st fun g σ hp => ?_
      obtain ⟨⟨⟨⟨hb, hq⟩, hj⟩, hv⟩, hgt⟩ := hp
      exact ⟨hb, qinv_skip hq (hv ▸ hgt) hj⟩
  · -- j := j + 1
    refine t_lassign fun σ ⟨hb, hq⟩ => ⟨_, rfl, ?_⟩
    simp only [qI, Base] at *
    loc_simp
    exact ⟨hb, hq⟩

/-- **The partition's body** meets every specification `partSpec L H A`. -/
theorem partition_rg (L H : Int) (A : List Int) :
    Triple program.table Γ (partSpec L H A).rely (partSpec L H A).guar (partSpec L H A).pre
      partition.body.toC ((partSpec L H A).post none) (partSpec L H A).post := by
  have st : ∀ {Φ}, Stable (Keep L H) (PA L H A Φ) := PA_stable (Act.le_refl _)
  dsimp only [partSpec]
  by_cases hfacts : 0 ≤ L ∧ L < H ∧ H < A.length
  rotate_left
  · exact Triple.pre Triple.false_pre st fun g σ ⟨_, h⟩ => hfacts h
  obtain ⟨hL0, hLH, hHl⟩ := hfacts
  have hlen : ∀ σ : State, (σ.glob.arrs a).length = (Mo L H A σ.glob).length := fun σ => by simp
  refine Triple.pre (P' := PA L H A (pPre L H A)) ?_ st fun g σ ⟨⟨h1, h2, h3⟩, _⟩ => ⟨⟨h1, h2⟩, h3⟩
  simp only [partition, partitionBody]
  refine Triple.seq (M := PA L H A (pPiv L H A)) ?_ ?_
  · -- piv := a[hi]
    refine t_lassign fun σ ⟨⟨h1, h2⟩, h4⟩ => ?_
    refine ⟨_, eval_read (L := L) (H := H) (A := A) (idx := V "hi") rfl (by omega)
      (by rw [hlen, h4]; omega) (by omega) (by omega), ?_⟩
    simp only [pPiv, pPre, Base] at *
    loc_simp
    exact ⟨⟨⟨h1, h2⟩, h4⟩, by rw [h4, h2]⟩
  refine Triple.seq (M := PA L H A (pI L H A)) ?_ ?_
  · -- i := lo - 1
    refine t_lassign fun σ hp => ⟨_, rfl, ?_⟩
    simp only [pI, pPiv, pPre, Base] at *
    loc_simp
    obtain ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ := hp
    exact ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, by rw [h1]⟩
  refine Triple.seq (M := PA L H A (qI L H A)) ?_ ?_
  · -- j := lo
    refine t_lassign fun σ hp => ⟨_, rfl, ?_⟩
    simp only [qI, Base] at *
    loc_simp
    obtain ⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩ := hp
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [h5, h6, h4, h1]
    exact qinv_init L H A hLH
  refine Triple.seq (M := PA L H A (qExit L H A)) ?_ ?_
  · -- the Lomuto loop
    simp only [partitionLoop]
    refine Triple.whileDo (P₁ := PA L H A (qBody L H A)) st ?_ ?_
    · intro g σ hq
      have hhi : σ.loc "hi" = H := hq.1.2
      refine ⟨_, rfl, fun hv => ⟨hq, ?_⟩, fun hv => ⟨hq, ?_⟩⟩
      · simpa [IntCmpOp.apply, hhi] using hv
      · simpa [IntCmpOp.apply, hhi] using hv
    · exact (partLoopBody_rg hL0 hHl).post (fun _ _ h => h) (fun _ _ _ h => h.elim)
  refine Triple.seq (M := PA L H A (qT1 L H A)) ?_ ?_
  · -- t := a[i + 1]
    refine t_lassign fun σ ⟨⟨hb, hq⟩, hx⟩ => ?_
    have hq' := hq
    obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
    refine ⟨_, eval_read (L := L) (H := H) (A := A) (idx := V "i" + 1) rfl (by omega)
      (by rw [hlen, hl]; omega) (by omega) (by omega), ?_⟩
    simp only [qT1, qExit, qI, Base, QInv] at *
    loc_simp
    exact ⟨⟨⟨hb, hq⟩, hx⟩, trivial⟩
  refine Triple.seq (M := PA L H A (qT2 L H A)) ?_ ?_
  · -- a[i + 1] := piv
    refine t_store fun σ hp => ?_
    obtain ⟨⟨⟨hb, hq⟩, hx⟩, ht⟩ := hp
    have hq' := hq
    obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
    exact ⟨σ.loc "i" + 1, σ.loc "piv", rfl, rfl, by omega, by omega, by omega, by rw [hl]; omega,
      Mo L H A σ.glob, ⟨⟨⟨hb, hq⟩, hx⟩, ht⟩, rfl⟩
  refine Triple.seq (M := PA L H A (qT3 L H A)) ?_ ?_
  · -- a[hi] := t
    refine t_store fun σ hp => ?_
    obtain ⟨M1, ⟨⟨⟨hb, hq⟩, hx⟩, ht⟩, hM⟩ := hp
    have hq' := hq
    obtain ⟨_, e5, e6, e7, e8, _, _, _, _, hl⟩ := hq'
    have hj : σ.loc "j" = H := by omega
    have hlenM : (Mo L H A σ.glob).length = M1.length := by rw [hM]; simp
    refine ⟨σ.loc "hi", σ.loc "t", rfl, rfl, by rw [hb.2]; omega, by rw [hb.2]; omega,
      by rw [hb.2]; omega, by rw [hlenM, hl, hb.2]; omega, ?_⟩
    show qT3 L H A _ _
    rw [hM, ht, hb.2]
    rw [hj] at hq
    exact pp_final hL0 hHl hq
  · -- return i + 1
    refine Triple.retv st (fun _ => PA_stable (Act.le_refl _)) fun g σ hp => ⟨_, rfl, _, rfl, hp⟩

end PartitionProof

end LHL.Conc.Programs.ParallelQuickSort.RGProof
