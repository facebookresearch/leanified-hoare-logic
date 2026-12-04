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
  Parallel quicksort in rely-guarantee: the list theory, the threads'
  models of the array, and the relies and guarantees.
  (`ParallelQuickSort.md`, the proof's description.)

  ## Lists at `Int` indices

  `El l k`, `l[k]` at an `Int` index, `0` outside, is `RG/Arrays.lean`'s
  `cellOf` on a list.  Two lists *agree outside* `[L, H]` (`Agree`) when
  they have the same length and the same cells outside the range.  For
  such lists, a permutation is a permutation of the segment
  (`perm_iff_seg`); from it, every cell of the range comes from the range
  (`seg_mem`), and permutations can be patched (`perm_patch`), which the
  join uses.  `Done A M L H` is `quickSortRec`'s contract for `[L, H]`:
  `M` agrees with `A` outside the range, is a permutation of it, and is
  sorted on it.  `PP` is what the partition leaves; `combine`, the
  quicksort body's reasoning, is the release's `qs_combine`
  (`refs/textbook/wp/quickSortRec.lean`) at `Int` indices.

  ## Models

  A procedure working on `[L, H]` sees the array through its *model*
  `Mo L H A γ`: the cells of `[L, H]` from the shared array, every other
  cell from a fixed list `A` (the array as the caller saw it), the shared
  array's length.  Leanified's `ParallelQuickSortIterRG.lean` (`mix`, `Mo`)
  does the same for its threads.  The model reads only what the rely keeps
  (`Mo_keep`), so every assertion written over the locals and the model is
  stable (`PA_stable`); a store into the range is a store into the model
  (`Mo_store`); and a callee's model on a sub-range, once the cells of the
  rest of the range are framed, is its caller's (`mix_frame`).

  ## Relies and guarantees

  `Keep L H`: the length of `a` and its cells in `[L, H]` stay.
  `Allow L H`: the length of `a`, its cells outside `[L, H]` and `n`
  stay.  The right thread reads `n` after the fork, so the left thread
  must guarantee to keep it, hence `Allow` carries `varSame n`.
-/
import LHLConc.RG
import LHLConc.Programs.ParallelQuickSort

namespace LHL.Conc.Programs.ParallelQuickSort.RGProof

open LHL LHL.Conc LHL.Conc.RG LHL.Lib

/-! ## Lists at `Int` indices -/

/-- `l[k]` at an `Int` index, `0` outside: `cellOf` on a list. -/
abbrev El (l : List Int) (k : Int) : Int := l[k.toNat]?.getD 0

theorem El_set_self {l : List Int} {k v : Int} (hl : k.toNat < l.length) :
    El (l.set k.toNat v) k = v :=
  getD_set_self hl

theorem El_set_ne {l : List Int} {j k v : Int} (hj : 0 ≤ j) (hk : 0 ≤ k) (h : j ≠ k) :
    El (l.set k.toNat v) j = El l j :=
  getD_set_ne (by omega)

theorem El_of_ge {l : List Int} {k : Int} (h : (l.length : Int) ≤ k) : El l k = 0 :=
  getD_of_le_length (by omega)

/-- Two lists of the same length with the same cells are equal. -/
theorem ext_El {l₁ l₂ : List Int} (hlen : l₁.length = l₂.length)
    (h : ∀ k : Int, 0 ≤ k → k < l₁.length → El l₁ k = El l₂ k) : l₁ = l₂ :=
  ext_getD hlen fun i hi => by
    have := h (i : Int) (by omega) (by omega)
    simpa only [El, Int.toNat_natCast] using this

/-- Swapping two cells: the length, a permutation, the two cells
    exchanged, the others kept. -/
theorem swap_facts {M : List Int} {i j : Int} (h0i : 0 ≤ i) (h0j : 0 ≤ j)
    (hi : i.toNat < M.length) (hj : j.toNat < M.length) :
    let M' := (M.set i.toNat (El M j)).set j.toNat (El M i)
    M'.length = M.length ∧ M'.Perm M ∧ El M' i = El M j ∧ El M' j = El M i ∧
      (∀ k, 0 ≤ k → k ≠ i → k ≠ j → El M' k = El M k) := by
  refine ⟨by simp only [List.length_set], swap_perm hi hj, ?_, ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [El_set_self (by simp only [List.length_set]; omega)]
    · rw [El_set_ne h0i h0j hij, El_set_self hi]
  · rw [El_set_self (by simp only [List.length_set]; omega)]
  · intro k h0k hki hkj
    rw [El_set_ne h0k h0j hkj, El_set_ne h0k h0i hki]

/-! ### Agreeing outside a range -/

/-- `X` and `Y` have the same length and the same cells outside `[L, H]`. -/
def Agree (X Y : List Int) (L H : Int) : Prop :=
  X.length = Y.length ∧ ∀ k, 0 ≤ k → (k < L ∨ H < k) → El X k = El Y k

theorem Agree.refl {X : List Int} {L H : Int} : Agree X X L H := ⟨rfl, fun _ _ _ => rfl⟩

theorem Agree.symm {X Y : List Int} {L H : Int} (h : Agree X Y L H) : Agree Y X L H :=
  ⟨h.1.symm, fun k h0 hk => (h.2 k h0 hk).symm⟩

theorem Agree.trans {X Y Z : List Int} {L H : Int} (h₁ : Agree X Y L H) (h₂ : Agree Y Z L H) :
    Agree X Z L H :=
  ⟨h₁.1.trans h₂.1, fun k h0 hk => (h₁.2 k h0 hk).trans (h₂.2 k h0 hk)⟩

/-- Agreeing outside a range, agreeing outside every range around it. -/
theorem Agree.mono {X Y : List Int} {L H L' H' : Int} (h : Agree X Y L' H') (hL : L ≤ L')
    (hH : H' ≤ H) : Agree X Y L H :=
  ⟨h.1, fun k h0 hk => h.2 k h0 (by omega)⟩

/-- The segment `[L, H]` of a list. -/
def seg (l : List Int) (L H : Int) : List Int := (l.take (H + 1).toNat).drop L.toNat

theorem split_seg (l : List Int) {L H : Int} (h : L.toNat ≤ (H + 1).toNat) :
    l = l.take L.toNat ++ (seg l L H ++ l.drop (H + 1).toNat) := by
  rw [seg, ← List.append_assoc]
  conv => lhs; rw [← List.take_append_drop (H + 1).toNat l]
  congr 1
  have : l.take L.toNat = (l.take (H + 1).toNat).take L.toNat := by
    rw [List.take_take]; congr 1; omega
  rw [this, List.take_append_drop]

theorem Agree.take {X Y : List Int} {L H : Int} (h : Agree X Y L H) (h0 : 0 ≤ L) :
    X.take L.toNat = Y.take L.toNat := by
  apply ext_getD (by simp [h.1])
  intro i hi
  rw [getD_take, getD_take]
  split
  · have := h.2 (i : Int) (by omega) (.inl (by omega))
    simpa only [El, Int.toNat_natCast] using this
  · rfl

theorem Agree.drop {X Y : List Int} {L H : Int} (h : Agree X Y L H) :
    X.drop (H + 1).toNat = Y.drop (H + 1).toNat := by
  apply ext_getD (by simp [h.1])
  intro i _
  rw [getD_drop, getD_drop]
  have := h.2 ((H + 1).toNat + i : Nat) (by omega) (.inr (by omega))
  simpa only [El, Int.toNat_natCast] using this

/-- **For lists agreeing outside `[L, H]`, a permutation is one of the
    segment.** -/
theorem perm_iff_seg {X Y : List Int} {L H : Int} (h : Agree X Y L H) (h0 : 0 ≤ L)
    (hLH : L ≤ H + 1) : X.Perm Y ↔ (seg X L H).Perm (seg Y L H) := by
  have hle : L.toNat ≤ (H + 1).toNat := by omega
  conv => lhs; rw [split_seg X hle, split_seg Y hle, h.take h0, h.drop]
  rw [List.perm_append_left_iff, List.perm_append_right_iff]

theorem getD_seg {l : List Int} {L H : Int} {i : Nat} (h0 : 0 ≤ L) :
    (seg l L H)[i]?.getD 0 = if L.toNat + i < (H + 1).toNat then El l (L + i) else 0 := by
  rw [seg, getD_drop, getD_take]
  have : (L + (i : Int)).toNat = L.toNat + i := by omega
  simp only [El, this]

/-- Lists with the same cells on `[L, H]` have the same segment. -/
theorem seg_congr {X Y : List Int} {L H : Int} (h0 : 0 ≤ L)
    (hlen : X.length = Y.length) (h : ∀ k, L ≤ k → k ≤ H → El X k = El Y k) :
    seg X L H = seg Y L H := by
  apply ext_getD (by simp [seg, hlen])
  intro i _
  rw [getD_seg h0, getD_seg h0]
  split
  · exact h _ (by omega) (by omega)
  · rfl

/-- **Every cell of the range comes from the range**, in a permutation
    agreeing outside it. -/
theorem seg_mem {X Y : List Int} {L H k : Int} (hp : X.Perm Y) (h : Agree X Y L H)
    (h0 : 0 ≤ L) (hLH : L ≤ H + 1) (hH : H < X.length) (hk1 : L ≤ k) (hk2 : k ≤ H) :
    ∃ x, L ≤ x ∧ x ≤ H ∧ El X k = El Y x := by
  have hs := (perm_iff_seg h h0 hLH).1 hp
  have hmem : El X k ∈ seg X L H := by
    rw [mem_iff_getD]
    refine ⟨(k - L).toNat, ?_, ?_⟩
    · simp only [seg, List.length_drop, List.length_take]; omega
    · rw [getD_seg h0, ite_eq_left (by omega)]
      congr 1; omega
  obtain ⟨m, hm, hmv⟩ := mem_iff_getD.1 (hs.mem_iff.1 hmem)
  rw [getD_seg h0] at hmv
  simp only [seg, List.length_drop, List.length_take] at hm
  rw [ite_eq_left (by omega)] at hmv
  exact ⟨L + m, by omega, by omega, hmv.symm⟩

/-- **Patching a permutation**: `X'` and `Y'` agree outside `[L, H]` and
    have `X`'s and `Y`'s cells on it, `X` a permutation of `Y` agreeing
    with it outside; then `X'` is a permutation of `Y'`. -/
theorem perm_patch {X Y X' Y' : List Int} {L H : Int} (hp : X.Perm Y) (h : Agree X Y L H)
    (h' : Agree X' Y' L H) (h0 : 0 ≤ L) (hLH : L ≤ H + 1)
    (hX : X'.length = X.length) (hY : Y'.length = Y.length)
    (hXX : ∀ k, L ≤ k → k ≤ H → El X' k = El X k) (hYY : ∀ k, L ≤ k → k ≤ H → El Y' k = El Y k) :
    X'.Perm Y' := by
  rw [perm_iff_seg h' h0 hLH, seg_congr h0 hX hXX, seg_congr h0 hY hYY]
  exact (perm_iff_seg h h0 hLH).1 hp

/-! ### What the procedures leave -/

/-- Sorted on `[L, H]`. -/
def SortedOn (M : List Int) (L H : Int) : Prop :=
  ∀ i j, L ≤ i → i < j → j ≤ H → El M i ≤ El M j

/-- `quickSortRec`'s contract on `[L, H]`: `M` agrees with `A` outside the
    range, is a permutation of `A`, and is sorted on the range. -/
def Done (A M : List Int) (L H : Int) : Prop :=
  Agree M A L H ∧ M.Perm A ∧ SortedOn M L H

/-- Nothing to sort. -/
theorem Done.refl {A : List Int} {L H : Int} (h : H ≤ L) : Done A A L H :=
  ⟨Agree.refl, List.Perm.refl _, fun _ _ _ _ _ => by omega⟩

/-- What the partition of `[L, H]` leaves: the pivot at `P`, a permutation
    agreeing outside the range, the cells of `[L, P)` at most the pivot,
    those of `(P, H]` at least. -/
def PP (L H : Int) (A : List Int) (P : Int) (M : List Int) : Prop :=
  L ≤ P ∧ P ≤ H ∧ Agree M A L H ∧ M.Perm A ∧
    (∀ k, L ≤ k → k < P → El M k ≤ El M P) ∧ (∀ k, P < k → k ≤ H → El M P ≤ El M k)

/-- **The quicksort body's reasoning**: partitioned around `P`, `[L, P)`
    sorted, then `(P, H]` sorted, is `[L, H]` sorted. -/
theorem combine {A A1 A2 A3 : List Int} {L H P : Int} (h0 : 0 ≤ L) (hH : H < A.length)
    (hp : PP L H A P A1) (h2 : Done A1 A2 L (P - 1)) (h3 : Done A2 A3 (P + 1) H) :
    Done A A3 L H := by
  obtain ⟨hLP, hPH, hag1, hp1, hlo, hhi⟩ := hp
  obtain ⟨hag2, hp2, hs2⟩ := h2
  obtain ⟨hag3, hp3, hs3⟩ := h3
  have l1 := hag1.1
  have l2 := hag2.1
  have l3 := hag3.1
  refine ⟨((hag3.mono (by omega) (Int.le_refl _)).trans
    ((hag2.mono (Int.le_refl _) (by omega)).trans hag1)), hp3.trans (hp2.trans hp1), ?_⟩
  have vP : El A3 P = El A1 P := by
    rw [hag3.2 P (by omega) (.inl (by omega)), hag2.2 P (by omega) (.inr (by omega))]
  have vL : ∀ k, L ≤ k → k < P → El A3 k ≤ El A1 P := by
    intro k hk1 hk2
    rw [hag3.2 k (by omega) (.inl (by omega))]
    obtain ⟨x, hx1, hx2, hx⟩ := seg_mem hp2 hag2 h0 (by omega) (by omega) hk1 (by omega)
    rw [hx]; exact hlo x hx1 (by omega)
  have vR : ∀ k, P < k → k ≤ H → El A1 P ≤ El A3 k := by
    intro k hk1 hk2
    obtain ⟨y, hy1, hy2, hy⟩ := seg_mem hp3 hag3 (by omega) (by omega) (by omega) (by omega)
      hk2
    rw [hy, hag2.2 y (by omega) (.inr (by omega))]
    exact hhi y (by omega) hy2
  intro i j hi hij hj
  by_cases hjP : j < P
  · rw [hag3.2 i (by omega) (.inl (by omega)), hag3.2 j (by omega) (.inl (by omega))]
    exact hs2 i j hi hij (by omega)
  · by_cases hPi : P < i
    · exact hs3 i j (by omega) hij hj
    · have hi' : El A3 i ≤ El A1 P := by
        by_cases h : i < P
        · exact vL i hi h
        · rw [show i = P by omega, vP]; exact Int.le_refl _
      have hj' : El A1 P ≤ El A3 j := by
        by_cases h : P < j
        · exact vR j h hj
        · rw [show j = P by omega, vP]; exact Int.le_refl _
      exact Int.le_trans hi' hj'

/-! ## Models -/

/-- The cells of `a` in `[L, H]`, those of `A` elsewhere, `a`'s length. -/
def mix (L H : Int) (a A : List Int) : List Int :=
  (List.range a.length).map fun (k : Nat) =>
    if L ≤ (k : Int) ∧ (k : Int) ≤ H then a[k]?.getD 0 else A[k]?.getD 0

@[simp] theorem mix_length {L H : Int} {a A : List Int} : (mix L H a A).length = a.length := by
  simp [mix]

theorem El_mix {L H : Int} {a A : List Int} {k : Int} (h0 : 0 ≤ k) (hk : k < a.length) :
    El (mix L H a A) k = if L ≤ k ∧ k ≤ H then El a k else El A k := by
  have hk' : k.toNat < a.length := by omega
  simp only [El, mix, List.getElem?_map, List.getElem?_range hk', Option.map_some,
    Option.getD_some]
  have : ((k.toNat : Nat) : Int) = k := by omega
  rw [this]

theorem El_mix_in {L H : Int} {a A : List Int} {k : Int} (h0 : 0 ≤ k) (hL : L ≤ k) (hH : k ≤ H) :
    El (mix L H a A) k = El a k := by
  by_cases hk : k < a.length
  · rw [El_mix h0 hk, ite_eq_left ⟨hL, hH⟩]
  · rw [El_of_ge (by simp; omega), El_of_ge (by omega)]

theorem El_mix_out {L H : Int} {a A : List Int} {k : Int} (h0 : 0 ≤ k) (hk : k < a.length)
    (hout : k < L ∨ H < k) : El (mix L H a A) k = El A k := by
  rw [El_mix h0 hk, ite_eq_right (by omega)]

/-- A model agrees with its base outside its range. -/
theorem mix_agree {L H : Int} {a A : List Int} (hl : a.length = A.length) :
    Agree (mix L H a A) A L H := by
  refine ⟨by simp [hl], fun k h0 hk => ?_⟩
  by_cases hk' : k < a.length
  · exact El_mix_out h0 hk' hk
  · rw [El_of_ge (by simp; omega), El_of_ge (by omega)]

theorem mix_set {L H : Int} {a A : List Int} {k v : Int} (h0 : 0 ≤ k) (hL : L ≤ k) (hH : k ≤ H) :
    mix L H (a.set k.toNat v) A = (mix L H a A).set k.toNat v := by
  apply ext_El (by simp)
  intro j hj0 hj
  simp only [mix_length, List.length_set] at hj
  rw [El_mix hj0 (by simpa using hj)]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left ⟨hL, hH⟩, El_set_self (by omega), El_set_self (by simp; omega)]
  · rw [El_set_ne hj0 h0 hjk, El_set_ne hj0 h0 hjk, El_mix hj0 hj]

/-- The model reads only the length of `a` and its cells in the range. -/
theorem mix_congr {L H : Int} {a a' A : List Int} (hl : a'.length = a.length)
    (h : ∀ k : Int, 0 ≤ k → L ≤ k → k ≤ H → El a' k = El a k) : mix L H a' A = mix L H a A := by
  apply ext_El (by simp [hl])
  intro k h0 hk
  simp only [mix_length] at hk
  rw [El_mix h0 hk, El_mix h0 (by omega)]
  split
  · exact h k h0 (by omega) (by omega)
  · rfl

/-- The model of the whole array is the array. -/
theorem mix_full {L H : Int} {a A : List Int} (hL : L ≤ 0) (hH : (a.length : Int) ≤ H + 1) :
    mix L H a A = a := by
  apply ext_El (by simp)
  intro k h0 hk
  simp only [mix_length] at hk
  rw [El_mix h0 hk, ite_eq_left ⟨by omega, by omega⟩]

/-- A model is its base when the range holds the base's cells. -/
theorem mix_eq_of {L H : Int} {a A : List Int} (hl : a.length = A.length)
    (h : ∀ k : Int, 0 ≤ k → L ≤ k → k ≤ H → El a k = El A k) : mix L H a A = A := by
  apply ext_El (by simp [hl])
  intro k h0 hk
  simp only [mix_length] at hk
  rw [El_mix h0 hk]
  split
  · exact h k h0 (by omega) (by omega)
  · rfl

/-- The model on a sub-range, based on a model, is that model. -/
theorem mix_sub {L H L' H' : Int} {a A : List Int} (hL : L ≤ L') (hH : H' ≤ H) :
    mix L' H' a (mix L H a A) = mix L H a A :=
  mix_eq_of (by simp) fun k h0 h1 h2 => (El_mix_in h0 (by omega) (by omega)).symm

/-- **A callee's model is its caller's**, once the cells of the caller's
    range outside the callee's hold the callee's base `B`, which agrees
    with the caller's base `A` outside the caller's range. -/
theorem mix_frame {L H L' H' : Int} {a B A : List Int} (hL : L ≤ L') (hH : H' ≤ H)
    (hBA : Agree B A L H)
    (hfr : ∀ k : Int, 0 ≤ k → L ≤ k → k ≤ H → (k < L' ∨ H' < k) → El a k = El B k) :
    mix L H a A = mix L' H' a B := by
  apply ext_El (by simp)
  intro k h0 hk
  simp only [mix_length] at hk
  rw [El_mix h0 hk, El_mix h0 hk]
  by_cases h1 : L' ≤ k ∧ k ≤ H'
  · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h1]
  · rw [ite_eq_right h1]
    split
    · exact hfr k h0 (by omega) (by omega) (by omega)
    · exact (hBA.2 k h0 (by omega)).symm

/-! ## Relies, guarantees, views -/

abbrev a : GAVar := "a"
abbrev n : GVar := "n"

/-- The rely of a procedure (or a thread) working on `[L, H]`: the length
    of `a` and its cells in the range stay. -/
abbrev Keep (L H : Int) : Act Unit := Act.keepCells a L H

/-- Its guarantee: the length of `a`, its cells outside the range, and `n`
    stay. -/
abbrev Allow (L H : Int) : Act Unit := Act.onlyCells a L H ⊓ Act.varSame n

theorem allow_mono {L H L' H' : Int} (hL : L' ≤ L) (hH : H ≤ H') : Allow L H ≤ Allow L' H' :=
  Act.le_inf (Act.le_trans Act.inf_le_left (Act.onlyCells_mono hL hH)) Act.inf_le_right

/-- A store into the range is allowed. -/
theorem Guar.store_allow {σ : State} {L H k v : Int} (h0 : 0 ≤ k) (h₁ : L ≤ k) (h₂ : k ≤ H) :
    Guar (Allow L H) () σ () (σ.updArr a ((σ.glob.arrs a).set k.toNat v)) :=
  .of_gu ⟨⟨length_set_arr, fun j hj h => cellOf_set_ne hj h0 (by omega)⟩, rfl⟩

/-- The model of a procedure working on `[L, H]` based on `A`. -/
abbrev Mo (L H : Int) (A : List Int) (γ : GlobalState) : List Int := mix L H (γ.arrs a) A

theorem Mo_keep {L H : Int} {A : List Int} {γ γ' : GlobalState} (h : Keep L H () γ () γ') :
    Mo L H A γ' = Mo L H A γ :=
  mix_congr h.1 fun k h0 h1 h2 => h.2 k h0 h1 h2

theorem Mo_store {L H : Int} {A : List Int} {σ : State} {k v : Int} (h0 : 0 ≤ k) (hL : L ≤ k)
    (hH : k ≤ H) :
    Mo L H A (σ.updArr a ((σ.glob.arrs a).set k.toNat v)).glob =
      (Mo L H A σ.glob).set k.toNat v := by
  simp only [Mo, State.updArr, upd, ite_true]
  exact mix_set h0 hL hH

/-- An assertion over the locals and the model. -/
def PA (L H : Int) (A : List Int) (Φ : (Var → Int) → List Int → Prop) : GAssn Unit :=
  fun _ σ => Φ σ.loc (Mo L H A σ.glob)

theorem PA_stable {L H : Int} {A : List Int} {Rl : Act Unit}
    {Φ : (Var → Int) → List Int → Prop} (hRl : Rl ≤ Keep L H) : Stable Rl (PA L H A Φ) := by
  intro g σ g' γ' h hr
  cases g; cases g'
  simp only [PA] at h ⊢
  rw [Mo_keep (hRl _ _ _ _ hr)]
  exact h

/-- A read of `a` in the range is a read of the model. -/
theorem eval_read {L H : Int} {A : List Int} {σ : State} {idx : Expr} {k : Int}
    (hi : evalExpr idx σ = .ok k) (h0 : 0 ≤ k) (hl : k < (σ.glob.arrs a).length) (hL : L ≤ k)
    (hH : k ≤ H) : evalExpr (.aread a idx) σ = .ok (El (Mo L H A σ.glob) k) := by
  rw [evalExpr_aread_of_lt hi h0 (by omega), El_mix_in h0 hL hH]

end LHL.Conc.Programs.ParallelQuickSort.RGProof
