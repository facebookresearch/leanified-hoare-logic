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
  Parallel quicksort, recursive (`Programs/ParallelQuickSort.lean`),
  proved in rely-guarantee: `parallelQuickSort_holds : CHolds spec
  program`, by the rules of `RG/` and `Triple.cholds`.  The proof's
  description is `ParallelQuickSort.md`.

  - `ParallelQuickSortRG/Model.lean`: the list theory, the models, the
    relies and guarantees.
  - `ParallelQuickSortRG/Partition.lean`: `partition`'s contract
    `partSpec` and its body.
  - This file: `quicksort`'s contract `qsSpec`, its body by the recursive
    call rule, the table `Γ` and its validity, the two threads, `main`
    and the theorem.

  ## Contracts

  One family per procedure, indexed by the range `[L, H]` and the base
  `A` of the model (`Mo L H A`: the shared array on `[L, H]`, `A`
  elsewhere), under the rely `Keep L H` and the guarantee `Allow L H`:

  - `partSpec L H A` (`0 ≤ L < H < |A|`): from the model `A`, returns
    `p` with the model partitioned around `p` (`PP`);
  - `qsSpec L H A` (`0 ≤ L`, `H < |A|`): from the model `A`, ends with
    the model `Done A · L H`: a permutation of `A` agreeing with it
    outside `[L, H]`, sorted on `[L, H]`.

  Whatever the shared array holds outside the range, the model reads
  `A` there; so the contract says what the procedure did to its range
  while the environment changes the rest.

  ## The recursive body

  `quicksort(L, H)` with `L < H` calls `partition(L, H)` (same range,
  same model, no frame), then `quicksort(L, p - 1)` with base `A1`, the
  caller's model at the call, framing the cells of `[p, H]`; then
  `quicksort(p + 1, H)` with base `A2`, framing those of `[L, p]`.  At
  each return the callee's model is the caller's (`mix_frame`), and the
  three results compose by `combine`.

  ## The fork

  `main` partitions `[0, n - 1]` (rely `⊥`; `n` framed through the call),
  names the array `A1` and the pivot's place `P` at the fork, and runs
  the left thread on `[0, P - 1]` and the right one on `[P + 1, n - 1]`.
  The left thread relies on `Keep 0 P`, so the pivot's cell is framed
  through its call and is in its post; the right thread relies on
  `Keep (P + 1) (n - 1) ⊓ varSame n`, as it reads `n`.  Each guarantee
  is in the other's rely.  At the join, the left post gives the model
  `M1` of the left side, the right one the model `M2` of the right side;
  the final array is `M1` with the right side patched in (`perm_patch`),
  and `combine` gives the whole array sorted and a permutation.
-/
import LHLConc.Programs.ParallelQuickSortRG.Partition

namespace LHL.Conc.Programs.ParallelQuickSort.RGProof

open LHL LHL.Conc LHL.Conc.RG LHL.Lib

/-! ## `quicksort`'s contract and the table -/

/-- `quicksort(L, H)`: from the model of `[L, H]` equal to `A`, ends with
    the model sorted on the range, a permutation of `A`. -/
def qsSpec (L H : Int) (A : List Int) : BodySpec Unit where
  rely := Keep L H
  guar := Allow L H
  pre := PA L H A fun ℓ M => (ℓ "lo" = L ∧ ℓ "hi" = H ∧ M = A) ∧ 0 ≤ L ∧ H < A.length
  post := fun _ => PA L H A fun _ M => Done A M L H

theorem qsSpec_post_stable {L H : Int} {A : List Int} (mv : Option Int) :
    Stable (qsSpec L H A).rely ((qsSpec L H A).post mv) := by
  dsimp only [qsSpec]; exact PA_stable (Act.le_refl _)

/-- The table: each procedure with every range and base. -/
def Γ : RGTable Unit := fun p S =>
  (p = "partition" ∧ ∃ L H A, S = partSpec L H A) ∨ (p = "quicksort" ∧ ∃ L H A, S = qsSpec L H A)

local macro "loc_simp" : tactic =>
  `(tactic| simp only [upd, Var.mk.injEq, String.reduceEq, ite_true, ite_false] at *)

/-! ## The recursive body -/

section Quicksort

variable (L H : Int) (A : List Int)

def sPre (ℓ : Var → Int) (M : List Int) : Prop := ℓ "lo" = L ∧ ℓ "hi" = H ∧ M = A
/-- After `p := partition(lo, hi)`. -/
def sPart (ℓ : Var → Int) (M : List Int) : Prop := ℓ "lo" = L ∧ ℓ "hi" = H ∧ PP L H A (ℓ "p") M
/-- After `quicksort(lo, p - 1)`, `A1` the model before it. -/
def sLeft (ℓ : Var → Int) (M : List Int) : Prop :=
  ℓ "lo" = L ∧ ℓ "hi" = H ∧ ∃ A1, PP L H A (ℓ "p") A1 ∧ Done A1 M L (ℓ "p" - 1)

variable {L H A}

/-- **`quicksort`'s body** meets every specification `qsSpec L H A`, by
    the recursive call rule: its calls read `partSpec` and `qsSpec` from
    the table. -/
theorem quicksort_rg (L H : Int) (A : List Int) :
    Triple program.table Γ (qsSpec L H A).rely (qsSpec L H A).guar (qsSpec L H A).pre
      quicksort.body.toC ((qsSpec L H A).post none) (qsSpec L H A).post := by
  have st : ∀ {Φ}, Stable (Keep L H) (PA L H A Φ) := PA_stable (Act.le_refl _)
  dsimp only [qsSpec]
  by_cases hfacts : 0 ≤ L ∧ H < A.length
  rotate_left
  · exact Triple.pre Triple.false_pre st fun g σ ⟨_, h⟩ => hfacts h
  obtain ⟨hL0, hHl⟩ := hfacts
  refine Triple.pre (P' := PA L H A (sPre L H A)) ?_ st fun g σ ⟨h, _⟩ => h
  simp only [quicksort, quicksortBody]
  refine Triple.ite (P₁ := PA L H A fun ℓ M => sPre L H A ℓ M ∧ L < H)
    (P₂ := PA L H A fun ℓ M => sPre L H A ℓ M ∧ ¬ L < H) st ?_ ?_ ?_
  · -- the test
    intro g σ hp
    have hp' := hp
    obtain ⟨h1, h2, _⟩ := hp'
    refine ⟨_, rfl, fun hv => ⟨hp, ?_⟩, fun hv => ⟨hp, ?_⟩⟩
    · simpa [IntCmpOp.apply, h1, h2] using hv
    · simpa [IntCmpOp.apply, h1, h2] using hv
  · refine Triple.seq (M := PA L H A (sPart L H A)) ?_ (Triple.seq (M := PA L H A (sLeft L H A)) ?_ ?_)
    · -- p := partition(lo, hi): same range, same model
      refine Triple.lcall st fun g σ hp => ?_
      obtain ⟨⟨h1, h2, h3⟩, hlt⟩ := hp
      refine ⟨[L, H], partition, partSpec L H A, by simp [evalArgs, evalExpr, h1, h2], rfl,
        .inl ⟨rfl, L, H, A, rfl⟩, ?_⟩
      refine CallOK.intro ?_ (Act.le_refl _) (Act.le_refl _) ?_
      · exact ⟨⟨rfl, rfl, h3⟩, hL0, hlt, hHl⟩
      · rintro mv g' τ ⟨v, rfl, hpp⟩
        simp only [RetPost.some_some]
        show sPart L H A _ _
        simp only [sPart]
        loc_simp
        exact ⟨h1, h2, hpp⟩
    · -- quicksort(lo, p - 1): base A1, the cells of [p, H] framed
      refine Triple.call st fun g σ hp => ?_
      obtain ⟨h1, h2, hpp⟩ := hp
      have hpp' := hpp
      obtain ⟨hLP, hPH, hag, _, _, _⟩ := hpp'
      have hlenA : (σ.glob.arrs a).length = A.length := by simpa using hag.1
      let P := σ.loc "p"
      let A1 := Mo L H A σ.glob
      refine ⟨[L, P - 1], quicksort, qsSpec L (P - 1) A1, by simp [evalArgs, evalExpr, h1, P,
        IntBinOp.apply], rfl, .inr ⟨rfl, L, P - 1, A1, rfl⟩, ?_⟩
      refine CallOK.framed (fun _ γ => ∀ k, 0 ≤ k → P ≤ k → k ≤ H → El (γ.arrs a) k = El A1 k)
        ?_ (Act.keepCells_mono (Int.le_refl _) (by omega)) (allow_mono (Int.le_refl _) (by omega))
        ?_ ?_ ?_ ?_
      · refine ⟨⟨rfl, rfl, mix_sub (Int.le_refl _) (by omega)⟩, hL0, ?_⟩
        simp only [A1, mix_length]; omega
      · intro k h0 hk1 hk2
        exact (El_mix_in h0 (by omega) hk2).symm
      · intro _ γ _ γ' ⟨_, hc⟩ hf k h0 hk1 hk2
        exact (hc k h0 (by omega) hk2).trans (hf k h0 hk1 hk2)
      · intro _ γ _ γ' ⟨⟨_, hc⟩, _⟩ hf k h0 hk1 hk2
        exact (hc k h0 (by omega)).trans (hf k h0 hk1 hk2)
      · intro mv g' τ hdone hf
        simp only [RetPost.dst_none]
        refine ⟨h1, h2, A1, hpp, ?_⟩
        show Done A1 (Mo L H A τ.glob) L (P - 1)
        have hdone' : Done A1 (Mo L (P - 1) A1 τ.glob) L (P - 1) := hdone
        have hlen : A1.length = (τ.glob.arrs a).length := by
          have := hdone'.1.1; simp only [mix_length] at this; omega
        have e : Mo L H A τ.glob = Mo L (P - 1) A1 τ.glob :=
          mix_frame (Int.le_refl _) (by omega) (mix_agree hlenA)
            fun k h0 hk1 hk2 hk => hf k h0 (by omega) hk2
        rw [e]; exact hdone'
    · -- quicksort(p + 1, hi): base A2, the cells of [L, p] framed
      refine Triple.call st fun g σ hp => ?_
      obtain ⟨h1, h2, A1, hpp, hdone⟩ := hp
      have hpp' := hpp
      obtain ⟨hLP, hPH, hag1, _, _, _⟩ := hpp'
      have hlenM : (σ.glob.arrs a).length = A.length := by
        have := hdone.1.1; have := hag1.1; simp only [mix_length] at *; omega
      let P := σ.loc "p"
      let A2 := Mo L H A σ.glob
      refine ⟨[P + 1, H], quicksort, qsSpec (P + 1) H A2, by simp [evalArgs, evalExpr, h2, P,
        IntBinOp.apply], rfl, .inr ⟨rfl, P + 1, H, A2, rfl⟩, ?_⟩
      refine CallOK.framed (fun _ γ => ∀ k, 0 ≤ k → L ≤ k → k ≤ P → El (γ.arrs a) k = El A2 k)
        ?_ (Act.keepCells_mono (by omega) (Int.le_refl _)) (allow_mono (by omega) (Int.le_refl _))
        ?_ ?_ ?_ ?_
      · refine ⟨⟨rfl, rfl, mix_sub (by omega) (Int.le_refl _)⟩, by omega, ?_⟩
        simp only [A2, mix_length]; omega
      · intro k h0 hk1 hk2
        exact (El_mix_in h0 hk1 (by omega)).symm
      · intro _ γ _ γ' ⟨_, hc⟩ hf k h0 hk1 hk2
        exact (hc k h0 hk1 (by omega)).trans (hf k h0 hk1 hk2)
      · intro _ γ _ γ' ⟨⟨_, hc⟩, _⟩ hf k h0 hk1 hk2
        exact (hc k h0 (by omega)).trans (hf k h0 hk1 hk2)
      · intro mv g' τ hdone2 hf
        simp only [RetPost.dst_none]
        show Done A (Mo L H A τ.glob) L H
        have hdone2' : Done A2 (Mo (P + 1) H A2 τ.glob) (P + 1) H := hdone2
        have e : Mo L H A τ.glob = Mo (P + 1) H A2 τ.glob :=
          mix_frame (by omega) (Int.le_refl _) (mix_agree hlenM)
            fun k h0 hk1 hk2 hk => hf k h0 hk1 (by omega)
        rw [e]
        exact combine hL0 hHl hpp hdone hdone2'
  · -- L ≥ H: nothing to do
    refine Triple.skip st fun g σ ⟨⟨_, _, h3⟩, hge⟩ => ?_
    show Done A (Mo L H A σ.glob) L H
    rw [h3]; exact Done.refl (by omega)

end Quicksort

/-- **The table is valid**: every body meets every specification the
    table gives it, assuming the table (recursion). -/
theorem Γ_valid : Valid program.table Γ := by
  rintro p S (⟨rfl, L, H, A, rfl⟩ | ⟨rfl, L, H, A, rfl⟩)
  · exact ⟨partition, rfl, partSpec_post_stable, partition_rg L H A⟩
  · exact ⟨quicksort, rfl, qsSpec_post_stable, quicksort_rg L H A⟩

/-! ## The two threads

At the fork the array is `A1` and the pivot's place `P`, with
`0 ≤ P < N = |A1|`. -/

section Threads

variable (A1 : List Int) (P N : Int)

/-- The left thread's precondition: its model of `[0, P]` is `A1`. -/
def lPre : GAssn Unit := PA 0 P A1 fun ℓ M => ℓ "p" = P ∧ M = A1

/-- The left thread's post: its side sorted, the pivot's cell kept. -/
def lPost : GAssn Unit := fun _ σ =>
  Done A1 (Mo 0 (P - 1) A1 σ.glob) 0 (P - 1) ∧ El (σ.glob.arrs a) P = El A1 P

/-- The right thread's precondition: its model of `[P + 1, N - 1]` is
    `A1`, and `n = N`. -/
def rPre : GAssn Unit := fun _ σ =>
  σ.loc "p" = P ∧ σ.glob.vars n = N ∧ Mo (P + 1) (N - 1) A1 σ.glob = A1

/-- The right thread's post: its side sorted. -/
def rPost : GAssn Unit := PA (P + 1) (N - 1) A1 fun _ M => Done A1 M (P + 1) (N - 1)

/-- The right thread's rely: its range and `n` stay. -/
abbrev rRely : Act Unit := Keep (P + 1) (N - 1) ⊓ Act.varSame n

variable {A1 P N}

theorem lPost_stable (hP0 : 0 ≤ P) : Stable (Keep 0 P) (lPost A1 P) := by
  rintro _ σ _ γ' ⟨hd, hp⟩ hk
  refine ⟨?_, (hk.2 P hP0 hP0 (Int.le_refl _)).trans hp⟩
  show Done A1 (Mo 0 (P - 1) A1 γ') 0 (P - 1)
  rw [Mo_keep (Act.keepCells_mono (Int.le_refl _) (by omega) _ _ _ _ hk)]; exact hd

theorem rPost_stable : Stable (rRely P N) (rPost A1 P N) :=
  PA_stable Act.inf_le_left

theorem left_rg (hP0 : 0 ≤ P) (hPl : P < A1.length) :
    Triple program.table Γ (Keep 0 P) (Allow 0 (P - 1)) (lPre A1 P) left (lPost A1 P)
      (fun _ => lPost A1 P) := by
  refine Triple.call (PA_stable (Act.le_refl _)) fun g σ hp => ?_
  obtain ⟨h1, h2⟩ := hp
  refine ⟨[0, P - 1], quicksort, qsSpec 0 (P - 1) A1, by simp [evalArgs, evalExpr, h1,
    IntBinOp.apply], rfl, .inr ⟨rfl, 0, P - 1, A1, rfl⟩, ?_⟩
  have hlen : (σ.glob.arrs a).length = A1.length := by
    have := congrArg List.length h2; simpa using this
  have hcell : ∀ k, 0 ≤ k → k ≤ P → El (σ.glob.arrs a) k = El A1 k := fun k h0 hk => by
    have := congrArg (El · k) h2
    rw [El_mix_in h0 h0 hk] at this; exact this
  refine CallOK.framed (fun _ γ => El (γ.arrs a) P = El A1 P) ?_
    (Act.keepCells_mono (Int.le_refl _) (by omega)) (Act.le_refl _) (hcell P hP0 (Int.le_refl _))
    ?_ ?_ ?_
  · refine ⟨⟨rfl, rfl, mix_eq_of hlen fun k h0 _ hk => hcell k h0 (by omega)⟩, Int.le_refl _,
      by omega⟩
  · intro _ γ _ γ' ⟨_, hc⟩ hf
    exact (hc P hP0 hP0 (Int.le_refl _)).trans hf
  · intro _ γ _ γ' ⟨⟨_, hc⟩, _⟩ hf
    exact (hc P hP0 (.inr (by omega))).trans hf
  · intro mv g' τ hdone hf
    simp only [RetPost.dst_none]
    exact ⟨hdone, hf⟩

theorem right_rg (hP0 : 0 ≤ P) (hN : A1.length = N) :
    Triple program.table Γ (rRely P N) (Allow (P + 1) (N - 1)) (rPre A1 P N) right
      (rPost A1 P N) (fun _ => rPost A1 P N) := by
  have st : Stable (rRely P N) (rPre A1 P N) := by
    rintro _ σ _ γ' ⟨h1, h2, h3⟩ ⟨hk, hn⟩
    refine ⟨h1, ?_, ?_⟩
    · exact hn.trans h2
    · show Mo (P + 1) (N - 1) A1 γ' = A1
      rw [Mo_keep hk]; exact h3
  refine Triple.call st fun g σ hp => ?_
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨[P + 1, N - 1], quicksort, qsSpec (P + 1) (N - 1) A1, by simp [evalArgs, evalExpr, h1,
    h2, IntBinOp.apply], rfl, .inr ⟨rfl, P + 1, N - 1, A1, rfl⟩, ?_⟩
  refine CallOK.intro ⟨⟨rfl, rfl, h3⟩, by omega, by omega⟩ Act.inf_le_left (Act.le_refl _) ?_
  intro mv g' τ hdone
  simp only [RetPost.dst_none]
  exact hdone

/-- **The join**: the left side's model `M1`, with the right side patched
    in, is the final array; partitioned at the fork, it is sorted and a
    permutation of the entry array. -/
theorem join {A0 : List Int} {γ : GlobalState} (hN : A0.length = N) (hP0 : 0 ≤ P) (hPN : P < N)
    (hpp : PP 0 (N - 1) A0 P A1)
    (hl : Done A1 (Mo 0 (P - 1) A1 γ) 0 (P - 1)) (hp : El (γ.arrs a) P = El A1 P)
    (hr : Done A1 (Mo (P + 1) (N - 1) A1 γ) (P + 1) (N - 1)) :
    Done A0 (γ.arrs a) 0 (N - 1) := by
  let M1 := Mo 0 (P - 1) A1 γ
  let M2 := Mo (P + 1) (N - 1) A1 γ
  have hlen1 : A1.length = N := by have := hpp.2.2.1.1; omega
  have hlen : (γ.arrs a).length = N := by have := hr.1.1; simp only [mix_length] at this; omega
  have hag : Agree (γ.arrs a) M1 (P + 1) (N - 1) := by
    refine ⟨by simp [M1], fun k h0 hk => ?_⟩
    by_cases hkP : k < P
    · exact (El_mix_in h0 h0 (by omega)).symm
    · by_cases hkN : k < N
      · rw [show k = P by omega, hp]
        exact (El_mix_out hP0 (by omega) (.inr (by omega))).symm
      · rw [El_of_ge (by omega), El_of_ge (by simp [M1]; omega)]
  have hside : ∀ k, P + 1 ≤ k → k ≤ N - 1 → El M2 k = El (γ.arrs a) k := fun k h1 h2 =>
    El_mix_in (by omega) h1 h2
  have h3 : Done M1 (γ.arrs a) (P + 1) (N - 1) := by
    refine ⟨hag, perm_patch hr.2.1 hr.1 hag (by omega) (by omega) (by simp)
      (by simp [M1]; omega) (fun k h1 h2 => (hside k h1 h2).symm)
      (fun k h1 h2 => El_mix_out (by omega) (by omega) (.inr (by omega))), ?_⟩
    intro i j hi hij hj
    rw [← hside i hi (by omega), ← hside j (by omega) hj]
    exact hr.2.2 i j hi hij hj
  exact combine (Int.le_refl _) (by omega) hpp hl h3

end Threads

/-! ## `main` -/

/-- The entry state's facts: `n = N ≥ 0`, `a = A0` of `N` cells. -/
def mPre (σ₀ : State) : GAssn Unit := fun _ σ =>
  σ.glob.arrs a = σ₀.glob.arrs a ∧ σ.glob.vars n = σ₀.glob.vars n ∧ 0 ≤ σ₀.glob.vars n ∧
    (σ₀.glob.arrs a).length = σ₀.glob.vars n

/-- After `main`'s partition, `A0` and `N` the entry state's. -/
def mPart (A0 : List Int) (N : Int) : GAssn Unit := fun _ σ =>
  σ.glob.vars n = N ∧ A0.length = N ∧ 1 < N ∧ PP 0 (N - 1) A0 (σ.loc "p") (σ.glob.arrs a)

/-- At the fork, the array `A1` and the pivot's place `P` named. -/
def mFork (A0 A1 : List Int) (N P : Int) : GAssn Unit := fun _ σ =>
  σ.glob.arrs a = A1 ∧ σ.loc "p" = P ∧ σ.glob.vars n = N ∧ A0.length = N ∧ 1 < N ∧
    PP 0 (N - 1) A0 P A1

/-- Sorted by `El`, `Sorted`. -/
theorem sorted_of {l : List Int} (h : SortedOn l 0 (l.length - 1)) :
    Bench.Textbook.QuickSortRec.Sorted l := by
  unfold Bench.Textbook.QuickSortRec.Sorted
  rw [pairwise_iff_getD]
  intro i j hij hj
  have := h i j (by omega) (by omega) (by omega)
  simpa only [El, Int.toNat_natCast] using this

theorem main_rg (σ₀ : State) :
    Triple program.table Γ ⊥ ⊤ (mPre σ₀) program.main (fun _ => spec.post σ₀)
      (fun _ _ => spec.post σ₀) := by
  let A0 := σ₀.glob.arrs a
  let N := σ₀.glob.vars n
  refine Triple.ite (P₁ := fun g σ => mPre σ₀ g σ ∧ 1 < N)
    (P₂ := fun g σ => mPre σ₀ g σ ∧ ¬ 1 < N) Stable.bot ?_ ?_ ?_
  · -- the test
    intro g σ hp
    have hp' := hp
    obtain ⟨_, h2, _, _⟩ := hp'
    refine ⟨_, rfl, fun hv => ⟨hp, ?_⟩, fun hv => ⟨hp, ?_⟩⟩
    · simp [IntCmpOp.apply, h2] at hv; omega
    · simp [IntCmpOp.apply, h2] at hv; omega
  · refine Triple.seq (M := mPart A0 N) ?_ ?_
    · -- p := partition(0, n - 1), `n` framed
      refine Triple.lcall Stable.bot fun g σ hp => ?_
      obtain ⟨⟨h1, h2, h3, h4⟩, hN⟩ := hp
      refine ⟨[0, N - 1], partition, partSpec 0 (N - 1) A0, by simp [evalArgs, evalExpr, h2,
        IntBinOp.apply, N], rfl, .inl ⟨rfl, 0, N - 1, A0, rfl⟩, ?_⟩
      refine CallOK.framed (fun _ γ => γ.vars n = N) ?_ (Act.bot_le _) (Act.le_top _) h2
        (Act.le_trans (Act.bot_le _) (Act.bot_le _)) ?_ ?_
      · refine ⟨⟨rfl, rfl, ?_⟩, Int.le_refl _, by omega, by simp only [A0]; omega⟩
        show mix 0 (N - 1) (σ.glob.arrs a) A0 = A0
        rw [mix_full (Int.le_refl _) (by rw [h1]; simp only [N] at h4 ⊢; omega), h1]
      · intro _ γ _ γ' ⟨_, hn⟩ hf
        exact hn.trans hf
      · rintro mv g' τ ⟨v, rfl, hpp⟩ hf
        simp only [RetPost.some_some]
        have hlen : (τ.glob.arrs a).length = A0.length := by
          have := hpp.2.2.1.1; simpa using this
        refine ⟨hf, by simp only [A0, N]; omega, hN, ?_⟩
        simp only [upd, ite_true]
        have e : Mo 0 (N - 1) A0 τ.glob = τ.glob.arrs a :=
          mix_full (Int.le_refl _) (by rw [hlen]; simp only [A0, N]; omega)
        rw [e] at hpp
        exact hpp
    · -- the fork: the array and the pivot's place named
      refine Triple.pre (P' := fun g σ => ∃ A1 P, mFork A0 A1 N P g σ) ?_ Stable.bot
        fun g σ ⟨h1, h2, h3, h4⟩ => ⟨_, _, rfl, rfl, h1, h2, h3, h4⟩
      refine Triple.exists_pre fun A1 => Triple.exists_pre fun P => ?_
      by_cases hf : A0.length = N ∧ 1 < N ∧ PP 0 (N - 1) A0 P A1
      rotate_left
      · exact Triple.pre Triple.false_pre Stable.bot fun g σ ⟨_, _, _, h4, h5, h6⟩ =>
          hf ⟨h4, h5, h6⟩
      obtain ⟨hN, h1N, hpp⟩ := hf
      have hP0 : 0 ≤ P := hpp.1
      have hPN : P < N := by have := hpp.2.1; omega
      have hlen1 : A1.length = N := by have := hpp.2.2.1.1; omega
      refine Triple.par (left_rg (A1 := A1) hP0 (by omega)) (right_rg hP0 hlen1)
        (lPost_stable hP0) rPost_stable ?_ ?_ (Act.le_top _) Stable.bot ?_ ?_
      · exact Act.bot_sup_le (Act.le_trans Act.inf_le_left
          (Act.onlyCells_le_keepCells (.inr (by omega))))
      · exact Act.bot_sup_le (Act.le_inf (Act.le_trans Act.inf_le_left
          (Act.onlyCells_le_keepCells (.inl (by omega)))) Act.inf_le_right)
      · rintro g σ ⟨h1, h2, h3, _⟩
        refine ⟨⟨h2, ?_⟩, ⟨h2, h3, ?_⟩⟩
        · show mix 0 P (σ.glob.arrs a) A1 = A1
          rw [h1]; exact mix_eq_of rfl fun _ _ _ _ => rfl
        · show mix (P + 1) (N - 1) (σ.glob.arrs a) A1 = A1
          rw [h1]; exact mix_eq_of rfl fun _ _ _ _ => rfl
      · intro g σ ℓ ⟨hl, hp⟩ hr
        have hd := join hN hP0 hPN hpp hl hp hr
        have hlen : (σ.glob.arrs a).length = N := by have := hd.1.1; omega
        refine ⟨sorted_of ?_, hd.2.1⟩
        rw [hlen]; exact hd.2.2
  · -- n ≤ 1: already sorted
    refine Triple.skip Stable.bot fun g σ ⟨⟨h1, _, h3, h4⟩, hN⟩ => ?_
    show Bench.Textbook.QuickSortRec.Sorted (σ.glob.arrs a) ∧ (σ.glob.arrs a).Perm A0
    rw [h1]
    refine ⟨sorted_of fun i j hi hij hj => ?_, List.Perm.refl _⟩
    simp only [N] at h4 hN; omega

/-- **The recursive parallel quicksort is correct**: from an array of
    `n ≥ 0` cells, no interleaving faults, and every interleaving that
    ends leaves `a` sorted and a permutation of the entry array. -/
theorem parallelQuickSort_holds : CHolds spec program := by
  refine Triple.cholds (Rl := ⊥) (Gu := ⊤) Γ_valid mPre ?_ fun σ₀ _ _ => main_rg σ₀
  rintro σ₀ - ⟨h0, hlen⟩
  refine ⟨(), rfl, rfl, h0, ?_⟩
  show ((σ₀.arr "a").length : Int) = σ₀.gv "n"
  omega

end LHL.Conc.Programs.ParallelQuickSort.RGProof
