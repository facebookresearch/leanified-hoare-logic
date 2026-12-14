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
  Reachability by bounded paths, for `ReachCode.reachCode_wp`:
  `ReachIn g r j` says that a path of at most `r` edges leads from a root
  to `j`, which is what `r` marking rounds of `reachCode` mark.  In a
  well-formed memory every reachable node is reachable by a path of at
  most `M` edges (`reachIn_of_reachable`): the sets `ReachIn g r` grow
  with `r`, contain only nodes, and once one round adds nothing no later
  round does, so by counting they stop growing within `M` rounds.

  Ported unchanged from Leanified's `ReachGraph.lean`.
-/

import LHLConc.Programs.OnTheFlyGC.Graph

namespace LHL.Conc.Programs.OnTheFlyGC.ReachGraph

open Graph (Mem Reachable)

/-- A path of at most `r` edges leads from a root to `j`. -/
def ReachIn (g : Mem) : Nat → Int → Prop
  | 0, j => g.root j
  | r + 1, j => ReachIn g r j ∨ ∃ i b, ReachIn g r i ∧ j = g.tgt (i, b)

variable {g : Mem}

theorem ReachIn.root {r : Nat} {j : Int} (h : g.root j) : ReachIn g r j := by
  induction r with
  | zero => exact h
  | succ r ih => exact Or.inl ih

theorem ReachIn.mono {r s : Nat} (hrs : r ≤ s) {j : Int} (h : ReachIn g r j) : ReachIn g s j := by
  induction hrs with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem ReachIn.reachable {r : Nat} {j : Int} (h : ReachIn g r j) : Reachable g j := by
  induction r generalizing j with
  | zero => exact .root h
  | succ r ih =>
    rcases h with h | ⟨i, b, hi, rfl⟩
    · exact ih h
    · exact .step b (ih hi)

theorem reachable_node (hwf : g.WF) {j : Int} (h : Reachable g j) : g.node j := by
  induction h with
  | root hr => exact ⟨hr.1, by have := hwf.2.1; have := hr.2; omega⟩
  | step b _ ih =>
    have := hwf.2.2 _ ih
    cases b
    · exact this.1
    · exact this.2

theorem reachIn_of_reachable_exists {j : Int} (h : Reachable g j) : ∃ r, ReachIn g r j := by
  induction h with
  | root hr => exact ⟨0, hr⟩
  | step b _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r + 1, Or.inr ⟨_, b, hr, rfl⟩⟩

/-- Once a round adds nothing, no later round does. -/
theorem ReachIn.stable {r : Nat} (hs : ∀ k, ReachIn g (r + 1) k → ReachIn g r k) :
    ∀ m k, ReachIn g (r + m) k → ReachIn g r k := by
  intro m
  induction m with
  | zero => intro k h; exact h
  | succ m ih =>
    intro k h
    rcases h with h | ⟨i, b, hi, rfl⟩
    · exact ih k h
    · exact hs _ (Or.inr ⟨i, b, ih i hi, rfl⟩)

theorem countP_lt {α : Type} {l : List α} {p q : α → Bool} (hpq : ∀ x ∈ l, p x → q x)
    (h : ∃ x ∈ l, q x ∧ ¬ p x) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    have hle : l.countP p ≤ l.countP q :=
      List.countP_mono_left (fun x hx => hpq x (List.mem_cons_of_mem a hx))
    have hpa := hpq a List.mem_cons_self
    obtain ⟨x, hx, hqx, hpx⟩ := h
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [Bool.not_eq_true] at hpx
      simp only [hqx, hpx, Bool.false_eq_true, ↓reduceIte]
      omega
    · have := ih (fun y hy => hpq y (List.mem_cons_of_mem a hy)) ⟨x, hx, hqx, hpx⟩
      cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

open Classical in
/-- How many of the nodes `0 … n-1` a path of at most `r` edges reaches. -/
noncomputable def count (g : Mem) (n r : Nat) : Nat :=
  (List.range n).countP fun (k : Nat) => decide (ReachIn g r (k : Int))

theorem count_lt (hwf : g.WF) {n r : Nat} (hn : g.M = n)
    (hs : ¬ ∀ k, ReachIn g (r + 1) k → ReachIn g r k) : count g n r < count g n (r + 1) := by
  apply countP_lt
  · intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    exact Or.inl hx
  · simp only [Classical.not_forall] at hs
    obtain ⟨k, hk, hk'⟩ := hs
    have hnode := reachable_node hwf hk.reachable
    refine ⟨k.toNat, ?_, ?_, ?_⟩
    · simp only [List.mem_range]; have := hnode.1; have := hnode.2; have := hn; omega
    · simp only [decide_eq_true_eq]
      rwa [Int.toNat_of_nonneg hnode.1]
    · simp only [decide_eq_true_eq]
      rwa [Int.toNat_of_nonneg hnode.1]

/-- Some round within the first `M + 1` adds nothing. -/
theorem exists_stable (hwf : g.WF) {n : Nat} (hn : g.M = n) :
    ∃ r ≤ n, ∀ k, ReachIn g (r + 1) k → ReachIn g r k := by
  refine Classical.byContradiction fun hne => ?_
  have hgrow : ∀ r ≤ n + 1, r ≤ count g n r := by
    intro r
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have := count_lt hwf hn (fun hs => hne ⟨r, by omega, hs⟩)
      have := ih (by omega)
      omega
  have h1 := hgrow (n + 1) (Nat.le_refl _)
  have h2 : count g n (n + 1) ≤ n := by
    unfold count
    exact Nat.le_trans List.countP_le_length (by simp)
  omega

/-- In a well-formed memory, a path of at most `M` edges leads to every
reachable node. -/
theorem reachIn_of_reachable (hwf : g.WF) {j : Int} (h : Reachable g j) :
    ReachIn g g.M.toNat j := by
  obtain ⟨r₀, hr₀, hs⟩ := exists_stable hwf (n := g.M.toNat)
    (by have := hwf.2.1; have := hwf.1; omega)
  obtain ⟨r, hr⟩ := reachIn_of_reachable_exists h
  by_cases hle : r ≤ r₀
  · exact (hr.mono hle).mono hr₀
  · have := ReachIn.stable hs (r - r₀) j (by rwa [Nat.add_sub_cancel' (by omega)])
    exact this.mono hr₀

end LHL.Conc.Programs.OnTheFlyGC.ReachGraph
