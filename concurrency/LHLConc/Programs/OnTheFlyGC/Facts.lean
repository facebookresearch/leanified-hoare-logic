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
  What the coarse- and fine-grained proofs share beyond the graph theory:

  - `Base γ`: the shared state's memory well formed, its colours valid,
    its five arrays of `M` cells; it holds at every entry state the
    specification admits (`base_of_pre`, `lens_of_entry`) and both
    threads keep it.
  - Evaluation of the programs' expressions on such states.
  - `atomicPost_of_wp`: an atomic body's premise (Core's `Safe`) from a
    derivation in the release's WP calculus, `LHL.WP.sound`.
  - The atomic operations both collectors share, as WP derivations with
    their effect on the memory: `shade e` (`shade_wp`), the checked
    append (`appendChecked_wp`).
  - The collector's phase assertions (Leanified's `CoarseInv.lean`):
    `NoBlack`, `RootsBelow`, the scan's argument (`Seen`, `Scan`, `Scan'`)
    with its arithmetic modulo `M`, and the appending invariant `AppInv`.
-/
import LHLConc.Programs.OnTheFlyGC.GraphLemmas
import LHLConc.Programs.OnTheFlyGC.ReachCode
import LHLConc.RG
import LHL.WP.WPSoundAndComplete

namespace LHL.Conc.Programs.OnTheFlyGC

open LHL LHL.Conc LHL.Conc.RG LHL.WP
open Graph (Mem Reachable PropTo BW P1 P2 P3 Edge cellN)

/-! ## The shared state -/

/-- What always holds of the shared state. -/
structure Base (γ : GlobalState) : Prop where
  wf : (Mem.of γ).WF
  colOk : (Mem.of γ).ColOk
  lenLeft : (γ.arrs "left").length = (γ.vars "M").toNat
  lenRight : (γ.arrs "right").length = (γ.vars "M").toNat
  lenCol : (γ.arrs "col").length = (γ.vars "M").toNat
  lenMreach : (γ.arrs "mreach").length = (γ.vars "M").toNat
  lenCreach : (γ.arrs "creach").length = (γ.vars "M").toNat

/-- The five arrays have `M` cells. -/
def Lens (γ : GlobalState) : Prop :=
  (γ.arrs "left").length = (γ.vars "M").toNat ∧ (γ.arrs "right").length = (γ.vars "M").toNat ∧
    (γ.arrs "col").length = (γ.vars "M").toNat ∧ (γ.arrs "mreach").length = (γ.vars "M").toNat ∧
    (γ.arrs "creach").length = (γ.vars "M").toNat

/-- Every entry state's arrays have `M` cells. -/
theorem lens_of_entry {m c : CCmd} {σ : State} (h : (program m c).IsEntryState σ) : Lens σ.glob := by
  obtain ⟨gv, contents, rfl, hlen⟩ := h
  have h1 := hlen "left"; have h2 := hlen "right"; have h3 := hlen "col"
  have h4 := hlen "mreach"; have h5 := hlen "creach"
  simp only [program, arrays, findSize, M] at h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem cellN_eq_cell {σ : State} {a : GAVar} {j : Int} (hj : 0 ≤ j) :
    cellN σ.glob a j = cell σ a j := by
  simp [cellN, cell, hj]

/-- The precondition and the arrays' sizes give `Base`. -/
theorem base_of_pre {σ : State} (hpre : pre σ) (hlen : Lens σ.glob) : Base σ.glob := by
  obtain ⟨hR, hRM, he⟩ := hpre
  obtain ⟨h1, h2, h3, h4, h5⟩ := hlen
  refine ⟨⟨hR, hRM, fun j hj => ?_⟩, fun j hj => ?_, h1, h2, h3, h4, h5⟩
  · obtain ⟨hl, hr, -⟩ := he j hj.1 hj.2
    simp only [Mem.of, Mem.node, cellN_eq_cell hj.1] at hl hr ⊢
    exact ⟨hl, hr⟩
  · obtain ⟨-, -, hc⟩ := he j hj.1 hj.2
    simp only [Mem.of, cellN_eq_cell hj.1]
    omega

/-- `Base` of a new shared state, from the old one's: the memory well
    formed with valid colours, `M` kept, every array's length kept. -/
theorem Base.of {γ γ' : GlobalState} (h : Base γ) (hwf : (Mem.of γ').WF) (hc : (Mem.of γ').ColOk)
    (hM : γ'.vars "M" = γ.vars "M") (hlen : ∀ b, (γ'.arrs b).length = (γ.arrs b).length) :
    Base γ' :=
  ⟨hwf, hc, by rw [hlen, hM, h.lenLeft], by rw [hlen, hM, h.lenRight], by rw [hlen, hM, h.lenCol],
    by rw [hlen, hM, h.lenMreach], by rw [hlen, hM, h.lenCreach]⟩

theorem Base.two_le_M {γ : GlobalState} (h : Base γ) : 2 ≤ γ.vars "M" := by
  have h1 : 2 ≤ γ.vars "R" := h.wf.1
  have h2 : γ.vars "R" ≤ γ.vars "M" := h.wf.2.1
  omega

@[simp] theorem Mem.of_M {γ : GlobalState} : (Mem.of γ).M = γ.vars "M" := rfl
@[simp] theorem Mem.of_R {γ : GlobalState} : (Mem.of γ).R = γ.vars "R" := rfl

/-! ## States after a step -/

@[simp] theorem loc_updArr {τ : State} {b : GAVar} {l : List Int} : (τ.updArr b l).loc = τ.loc :=
  rfl
@[simp] theorem glob_updLocal {τ : State} {x : Var} {v : Int} : (τ.updLocal x v).glob = τ.glob :=
  rfl
@[simp] theorem loc_updLocal {τ : State} {x : Var} {v : Int} :
    (τ.updLocal x v).loc = upd τ.loc x v := rfl
@[simp] theorem vars_updArr {τ : State} {b : GAVar} {l : List Int} :
    (τ.updArr b l).glob.vars = τ.glob.vars := rfl
theorem arrs_updArr {τ : State} {b c : GAVar} {l : List Int} :
    (τ.updArr b l).glob.arrs c = if c = b then l else τ.glob.arrs c := rfl
@[simp] theorem arrs_updArr_self {τ : State} {b : GAVar} {l : List Int} :
    (τ.updArr b l).glob.arrs b = l := by simp [arrs_updArr]
theorem arrs_updArr_ne {τ : State} {b c : GAVar} {l : List Int} (h : c ≠ b) :
    (τ.updArr b l).glob.arrs c = τ.glob.arrs c := by simp [arrs_updArr, h]
theorem length_updArr_set {τ : State} {b c : GAVar} {k : Nat} {v : Int} :
    ((τ.updArr b ((τ.glob.arrs b).set k v)).glob.arrs c).length = (τ.glob.arrs c).length := by
  by_cases h : c = b
  · subst h; simp
  · rw [arrs_updArr_ne h]

/-! ## Evaluation -/

/-- An array read in bounds, as `cellN`. -/
theorem eval_read {σ : State} {a : GAVar} {e : Expr} {i : Int} (he : evalExpr e σ = .ok i)
    (h0 : 0 ≤ i) (hl : i.toNat < (σ.glob.arrs a).length) :
    evalExpr (A a e) σ = .ok (cellN σ.glob a i) := by
  rw [LHL.Lib.evalExpr_aread_of_lt he h0 hl]
  simp [cellN, h0]

/-- A read of `left`, `right` or `col` at a node of a `Base` state. -/
theorem eval_node {σ : State} (hb : Base σ.glob) {a : GAVar}
    (ha : a = "left" ∨ a = "right" ∨ a = "col") {e : Expr} {i : Int} (he : evalExpr e σ = .ok i)
    (hn : (Mem.of σ.glob).node i) : evalExpr (A a e) σ = .ok (cellN σ.glob a i) := by
  obtain ⟨h0, hM⟩ := hn
  simp only [Mem.of_M] at hM
  refine eval_read he h0 ?_
  rcases ha with rfl | rfl | rfl
  · rw [hb.lenLeft]; omega
  · rw [hb.lenRight]; omega
  · rw [hb.lenCol]; omega

theorem eval_eq {σ : State} {e₁ e₂ : Expr} {v₁ v₂ : Int} (h₁ : evalExpr e₁ σ = .ok v₁)
    (h₂ : evalExpr e₂ σ = .ok v₂) : evalBExpr (e₁ ==? e₂) σ = .ok (decide (v₁ = v₂)) := by
  simp only [evalBExpr, h₁, h₂]; rfl

theorem eval_lt {σ : State} {e₁ e₂ : Expr} {v₁ v₂ : Int} (h₁ : evalExpr e₁ σ = .ok v₁)
    (h₂ : evalExpr e₂ σ = .ok v₂) : evalBExpr (e₁ <? e₂) σ = .ok (decide (v₁ < v₂)) := by
  simp only [evalBExpr, h₁, h₂]; rfl

theorem eval_le {σ : State} {e₁ e₂ : Expr} {v₁ v₂ : Int} (h₁ : evalExpr e₁ σ = .ok v₁)
    (h₂ : evalExpr e₂ σ = .ok v₂) : evalBExpr (e₁ <=? e₂) σ = .ok (decide (v₁ ≤ v₂)) := by
  simp only [evalBExpr, h₁, h₂]; rfl

theorem cellN_node {γ : GlobalState} {a : GAVar} {j : Int} (hj : 0 ≤ j) :
    cellN γ a j = (γ.arrs a)[j.toNat]?.getD 0 := by
  simp [cellN, hj]

/-! ## Atomic bodies by WP -/

/-- An atomic body's premise from a WP derivation whose exits all fall
    through into `P`, every state of `P` reached by a guarantee step. -/
theorem atomicPost_of_wp {Gh : Type} {F : ProcTable} {Gu : Act Gh} {c : Cmd} {Q : GAssn Gh}
    {R : Option Int → GAssn Gh} {g : Gh} {σ : State} {P : Assn}
    (d : WpD F (ExactContracts F) c (okOnly P) σ)
    (h : ∀ τ, P τ → ∃ g', Guar Gu g σ g' τ ∧ Q g' τ) : AtomicPost F Gu c Q R g σ :=
  AtomicPost.mono (LHL.WP.sound (LHL.WP.exact_valid F) d) fun e he => match e, he with
    | .ok τ, he => h τ he

/-! ## Shading -/

/-- The state after shading node `j`. -/
def shadeSt (σ : State) (j : Int) : State :=
  if cellN σ.glob "col" j = white then σ.updArr "col" ((σ.glob.arrs "col").set j.toNat grey) else σ

/-- `shade e`, `e` evaluating to a cell `j` of `col`, ends in `shadeSt σ j`. -/
theorem shade_wp {F : ProcTable} {Γ : Contracts} {σ : State} {e : Expr} {j : Int}
    (he : evalExpr e σ = .ok j) (hj0 : 0 ≤ j) (hjl : j.toNat < (σ.glob.arrs "col").length) :
    WpD F Γ (shade e) (okOnly fun τ => τ = shadeSt σ j) σ := by
  have hr := eval_read (a := "col") he hj0 hjl
  by_cases hw : cellN σ.glob "col" j = white
  · refine .ite_true (by rw [eval_eq hr rfl]; simp [hw]) (.store he rfl hj0 hjl ?_)
    show _ = shadeSt σ j
    simp [shadeSt, hw]
  · refine .ite_false (by rw [eval_eq hr rfl]; simp [hw]) (.skip ?_)
    show _ = shadeSt σ j
    simp [shadeSt, hw]

@[simp] theorem shadeSt_loc {σ : State} {j : Int} : (shadeSt σ j).loc = σ.loc := by
  unfold shadeSt; split <;> rfl

@[simp] theorem shadeSt_vars {σ : State} {j : Int} : (shadeSt σ j).glob.vars = σ.glob.vars := by
  unfold shadeSt; split <;> rfl

theorem shadeSt_arrs {σ : State} {j : Int} {a : GAVar} (ha : a ≠ "col") :
    (shadeSt σ j).glob.arrs a = σ.glob.arrs a := by
  unfold shadeSt; split
  · exact arrs_updArr_ne ha
  · rfl

theorem shadeSt_len {σ : State} {j : Int} {a : GAVar} :
    ((shadeSt σ j).glob.arrs a).length = (σ.glob.arrs a).length := by
  unfold shadeSt; split
  · exact length_updArr_set
  · rfl

theorem of_shadeSt {σ : State} {j : Int} (hj0 : 0 ≤ j) (hjl : j.toNat < (σ.glob.arrs "col").length) :
    Mem.of (shadeSt σ j).glob = (Mem.of σ.glob).shade j := by
  have hc : (Mem.of σ.glob).col j = cellN σ.glob "col" j := rfl
  unfold shadeSt Mem.shade
  rw [hc]
  split
  · exact Graph.of_store_col hj0 hjl
  · rfl

theorem base_shadeSt {σ : State} {j : Int} (hb : Base σ.glob) (hj0 : 0 ≤ j)
    (hjl : j.toNat < (σ.glob.arrs "col").length) : Base (shadeSt σ j).glob := by
  have h := of_shadeSt hj0 hjl
  exact hb.of (by rw [h]; exact Graph.WF.shade hb.wf) (by rw [h]; exact Graph.ColOk.shade hb.colOk _)
    (by rw [shadeSt_vars]) fun _ => shadeSt_len

/-- A node's index is in bounds of `col`. -/
theorem col_bound {γ : GlobalState} (hb : Base γ) {j : Int} (hn : (Mem.of γ).node j) :
    j.toNat < (γ.arrs "col").length := by
  obtain ⟨h0, hM⟩ := hn; simp only [Mem.of_M] at hM; rw [hb.lenCol]; omega

/-! ## The collector's phase assertions (Leanified's `CoarseInv.lean`) -/

/-- No node is black. -/
def NoBlack (g : Mem) : Prop := ∀ j, g.node j → g.col j ≠ black

/-- The roots below `n` are not white. -/
def RootsBelow (g : Mem) (n : Int) : Prop := ∀ j, 0 ≤ j → j < n → g.col j ≠ white

/-- `x` is among the `M - k` nodes before `i` (modulo `M`): those the
    marking cycle examined since `k` was last set to `M`. -/
def Seen (g : Mem) (i k x : Int) : Prop := ∃ d, 1 ≤ d ∧ d ≤ g.M - k ∧ x = (i - d) % g.M

/-- The scan's argument (§4): the target state, or a grey node the scan
    has not examined. -/
def Scan (g : Mem) (i k : Int) : Prop :=
  (g.NoGrey ∧ g.NoWhiteReach) ∨ ∃ x, ¬ Seen g i k x ∧ g.col x = grey

/-- `Scan`, the grey node being other than `i`: after reading `col[i]` not
    grey. -/
def Scan' (g : Mem) (i k : Int) : Prop :=
  (g.NoGrey ∧ g.NoWhiteReach) ∨ ∃ x, ¬ Seen g i k x ∧ x ≠ i ∧ g.col x = grey

/-- The appending cycle's invariant at node `i` (§4). -/
def AppInv (g : Mem) (i : Int) : Prop :=
  (∀ j, g.node j → j < i → g.col j ≠ black) ∧
    ∀ j, g.node j → i ≤ j → g.col j ≠ grey ∧ (g.col j = white → ¬ Reachable g j)

theorem P3.of_P1 {g : Mem} (h : P1 g) (last : Edge) : P3 g last := fun e he => (h e he).elim

theorem P1.of_noBlack {g : Mem} (h : NoBlack g) : P1 g := fun _ he => h _ he.1 he.2.1

theorem noBlack_of_pre {σ : State} (hpre : pre σ) : NoBlack (Mem.of σ.glob) := by
  intro j hj
  obtain ⟨-, -, he⟩ := hpre
  obtain ⟨-, -, hc⟩ := he j hj.1 hj.2
  simp only [Mem.of, cellN_eq_cell hj.1, white, grey, black] at hc ⊢
  omega

/-- A grey cell is a node's: `Mem.of` reads white outside the array. -/
theorem node_of_grey {γ : GlobalState} (hB : Base γ) {x : Int} (h : (Mem.of γ).col x = grey) :
    (Mem.of γ).node x := by
  simp only [Mem.of, cellN] at h
  by_cases h0 : 0 ≤ x
  · rw [ite_eq_left h0] at h
    refine ⟨h0, ?_⟩
    have hl : x.toNat < (γ.arrs "col").length := by
      refine Classical.byContradiction fun hl => ?_
      rw [List.getElem?_eq_none (by omega)] at h
      exact absurd h (by decide)
    rw [hB.lenCol] at hl
    simp only [Mem.of_M]
    omega
  · rw [ite_eq_right h0] at h
    exact absurd h (by decide)

/-! ### Indices modulo `M` -/

theorem emod_small {M y : Int} (h1 : -M ≤ y) (h2 : y < M) :
    y % M = if 0 ≤ y then y else y + M := by
  split
  · exact Int.emod_eq_of_lt ‹_› h2
  · rw [← Int.add_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The nodes the scan has examined, without `%`: those at distance at
    most `M - k` behind `i`. -/
theorem seen_iff {g : Mem} {i k x : Int} (hM : 0 < g.M) (hi0 : 0 ≤ i) (hiM : i < g.M)
    (hk : 0 ≤ k) :
    Seen g i k x ↔
      (0 ≤ x ∧ x < i ∧ i - x ≤ g.M - k) ∨ (i ≤ x ∧ x < g.M ∧ i - x + g.M ≤ g.M - k) := by
  constructor
  · rintro ⟨d, hd1, hd2, rfl⟩
    rw [emod_small (by omega) (by omega)]
    split <;> omega
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨i - x, by omega, h3, ?_⟩
      rw [emod_small (by omega) (by omega)]
      split <;> omega
    · refine ⟨i - x + g.M, by omega, h3, ?_⟩
      rw [emod_small (by omega) (by omega)]
      split <;> omega

/-- With `k = M` the scan has examined nothing. -/
theorem not_seen_M {g : Mem} {i x : Int} : ¬ Seen g i g.M x := by
  rintro ⟨d, h1, h2, _⟩
  omega

theorem succ_emod {M i : Int} (h0 : 0 ≤ i) (h1 : i < M) :
    (i + 1) % M = if i + 1 < M then i + 1 else 0 := by
  split
  · exact Int.emod_eq_of_lt (by omega) ‹_›
  · rw [show i + 1 = M by omega, Int.emod_self]

/-- After `k := k - 1` and the increment of `i`, the nodes examined are
    those examined before and `i`. -/
theorem seen_succ {g : Mem} {i k x : Int} (hi0 : 0 ≤ i) (hiM : i < g.M) (hk0 : 0 < k)
    (hkM : k ≤ g.M) (h : Seen g ((i + 1) % g.M) (k - 1) x) : Seen g i k x ∨ x = i := by
  have hM : 0 < g.M := by omega
  rw [succ_emod hi0 hiM] at h
  rw [seen_iff hM hi0 hiM (by omega)]
  split at h
  · rw [seen_iff hM (by omega) ‹_› (by omega)] at h
    omega
  · rw [seen_iff hM (by omega) (by omega) (by omega)] at h
    omega

/-- With `k = 0` the scan has examined every node. -/
theorem seen_zero {g : Mem} {i x : Int} (hi0 : 0 ≤ i) (hiM : i < g.M) (hx : g.node x) :
    Seen g i 0 x := by
  rw [seen_iff (by omega) hi0 hiM (Int.le_refl 0)]
  obtain ⟨h1, h2⟩ := hx
  omega

/-- With `k = M` the scan's argument holds under P2 alone: a grey node, or
    none and the target state. -/
theorem Scan.of_P2 {g : Mem} (h : P2 g) (j : Int) : Scan g j g.M := by
  by_cases hx : ∃ x, g.col x = grey
  · obtain ⟨x, hx⟩ := hx
    exact .inr ⟨x, not_seen_M, hx⟩
  · have hng : g.NoGrey := fun x hg => hx ⟨x, hg⟩
    exact .inl ⟨hng, Graph.NoWhiteReach.of_P2 h hng⟩

/-- Reading `col[i]` not grey: the grey node of the scan's argument is not
    `i`. -/
theorem Scan.scan' {g : Mem} {i k : Int} (h : Scan g i k) (hi : g.col i ≠ grey) : Scan' g i k := by
  rcases h with h | ⟨x, hx, hg⟩
  · exact .inl h
  · exact .inr ⟨x, hx, fun e => hi (e ▸ hg), hg⟩

/-- `Scan'` after `k := k - 1` and the increment of `i`. -/
theorem Scan'.next {g : Mem} {i k : Int} (hi0 : 0 ≤ i) (hiM : i < g.M) (hk0 : 0 < k)
    (hkM : k ≤ g.M) (h : Scan' g i k) : Scan g ((i + 1) % g.M) (k - 1) := by
  rcases h with h | ⟨x, hx, hxi, hg⟩
  · exact .inl h
  · refine .inr ⟨x, fun hs => ?_, hg⟩
    rcases seen_succ hi0 hiM hk0 hkM hs with hs | rfl
    · exact hx hs
    · exact hxi rfl

/-- At `k = 0` no node is grey (every node examined), so the target
    state. -/
theorem Scan.done {γ : GlobalState} (hB : Base γ) {i : Int} (hi0 : 0 ≤ i)
    (hiM : i < (Mem.of γ).M) (h : Scan (Mem.of γ) i 0) :
    (Mem.of γ).NoGrey ∧ (Mem.of γ).NoWhiteReach := by
  rcases h with h | ⟨x, hx, hg⟩
  · exact h
  · exact absurd (seen_zero hi0 hiM (node_of_grey hB hg)) hx

/-! ### The appending invariant -/

theorem AppInv.start {g : Mem} (hg : g.NoGrey) (hw : g.NoWhiteReach) : AppInv g 0 :=
  ⟨fun _ hj hlt => absurd hj.1 (by omega), fun j _ _ => ⟨hg j, fun hc hr => hw j hr hc⟩⟩

theorem AppInv.noBlack {g : Mem} {i : Int} (h : AppInv g i) (hi : g.M ≤ i) : NoBlack g :=
  fun j hj => h.1 j hj (by have := hj.2; omega)

/-- Node `i` is white and garbage, or black. -/
theorem AppInv.read {g : Mem} {i : Int} (h : AppInv g i) (hc : g.ColOk) (hi : g.node i) :
    (g.col i = white ∧ ¬ Reachable g i) ∨ g.col i = black := by
  obtain ⟨hg, hw⟩ := h.2 i hi (Int.le_refl i)
  rcases hc i hi with h' | h' | h'
  · exact .inl ⟨h', hw h'⟩
  · exact absurd h' hg
  · exact .inr h'

theorem AppInv.whiten {g : Mem} {i : Int} (h : AppInv g i) :
    AppInv (g.setCol i white) (i + 1) := by
  refine ⟨fun j hj hlt => ?_, fun j hj hle => ?_⟩
  · simp only [Mem.col_setCol]
    split
    · decide
    · exact h.1 j hj (by omega)
  · have hji : j ≠ i := by omega
    simp only [Mem.col_setCol, ite_eq_right hji, Graph.reachable_setCol]
    exact h.2 j hj (by omega)

theorem AppInv.append {g : Mem} {i : Int} (hwf : g.WF) (h : AppInv g i) (hi : g.node i)
    (hiw : g.col i = white) (hg : ¬ Reachable g i) : AppInv (g.append i) (i + 1) := by
  have hcol : (g.append i).col = g.col := by simp [Mem.append]
  refine ⟨fun j hj hlt => ?_, fun j hj hle => ?_⟩
  · rw [hcol]
    by_cases hji : j = i
    · subst hji; rw [hiw]; decide
    · exact h.1 j (by simpa [Mem.node, Mem.append] using hj) (by omega)
  · rw [hcol, Graph.reachable_append hwf hi hg]
    have hj' : g.node j := by simpa [Mem.node, Mem.append] using hj
    obtain ⟨h1, h2⟩ := h.2 j hj' (by omega)
    exact ⟨h1, fun hw hr => hr.elim (h2 hw) (by omega)⟩

/-! ## Recolouring and appending -/

/-- A colour stored at a node: the memory recoloured, `Base` kept. -/
theorem base_store_col {σ : State} {k v : Int} (h : Base σ.glob) (hk : 0 ≤ k)
    (hkM : k < σ.glob.vars "M") (hv : v = white ∨ v = grey ∨ v = black) :
    Base (σ.updArr "col" ((σ.glob.arrs "col").set k.toNat v)).glob ∧
      Mem.of (σ.updArr "col" ((σ.glob.arrs "col").set k.toNat v)).glob =
        (Mem.of σ.glob).setCol k v := by
  have hlen : k.toNat < (σ.glob.arrs "col").length := by have := h.lenCol; omega
  have heq := Graph.of_store_col (v := v) hk hlen
  refine ⟨h.of ?_ ?_ rfl fun _ => length_updArr_set, heq⟩
  · rw [heq]; exact Graph.WF.setCol h.wf
  · rw [heq]
    intro x hx
    simp only [Mem.col_setCol]
    split
    · exact hv
    · exact h.colOk x hx

/-- The atomic append from `σ`, node `i` garbage: every run that ends
    leaves `Base`, node `i` appended, `M`, `R`, `mreach` and the locals
    other than `reachCode`'s counters as they were. -/
theorem appendChecked_wp {F : ProcTable} {Γ : Contracts} {σ : State} (hb : Base σ.glob)
    (h0 : 0 ≤ σ.loc "i") (hM : σ.loc "i" < σ.glob.vars "M")
    (hg : ¬ Reachable (Mem.of σ.glob) (σ.loc "i")) :
    WpD F Γ appendChecked (okOnly fun τ => Base τ.glob ∧
      Mem.of τ.glob = (Mem.of σ.glob).append (σ.loc "i") ∧ τ.glob.vars = σ.glob.vars ∧
      τ.glob.arrs "mreach" = σ.glob.arrs "mreach" ∧
      ∀ y : Var, y ≠ "rj" → y ≠ "rr" → τ.loc y = σ.loc y) σ := by
  have hM2 := hb.two_le_M
  unfold appendChecked
  refine WpD.seq_ok (ReachCode.reachCode_wp (by decide) (by decide) hb.wf
    ⟨hb.lenLeft, hb.lenRight, hb.lenCreach⟩) fun τ ⟨hτ, hloc⟩ => ?_
  have hi : τ.loc "i" = σ.loc "i" := hloc _ (by decide) (by decide)
  have hvars : τ.glob.vars = σ.glob.vars := by rw [hτ]; rfl
  have harr : ∀ b : GAVar, b ≠ "creach" → τ.glob.arrs b = σ.glob.arrs b := fun b hb' => by
    rw [hτ]; simp [ReachCode.reachGlob, upd, hb']
  have hmem : Mem.of τ.glob = Mem.of σ.glob := by
    rw [hτ]; exact Graph.of_store_other (by decide) (by decide) (by decide)
  have hlen : ∀ b, (τ.glob.arrs b).length = (σ.glob.arrs b).length := fun b => by
    by_cases hb' : b = "creach"
    · subst hb'; rw [hτ]; simp [ReachCode.reachGlob, upd, ReachCode.reachMarks, hb.lenCreach]
    · rw [harr b hb']
  have hcr : (A "creach" (V "i") ==? 1) = (A "creach" (V "i") ==? 1) := rfl
  -- node `i` is unmarked
  have hci : evalExpr (A "creach" (V "i")) τ = .ok 0 := by
    have hil : (τ.loc "i").toNat < (τ.glob.arrs "creach").length := by
      rw [hlen, hb.lenCreach]; omega
    rw [eval_read rfl (by rw [hi]; exact h0) hil, hτ]
    simp only [ReachCode.reachGlob, cellN, ReachCode.reachMarks, hi, h0, upd, ite_true]
    have : (σ.loc "i").toNat < (σ.glob.vars "M").toNat := by omega
    simp [this, Int.toNat_of_nonneg h0, hg]
  clear hcr
  refine .ite_false (by rw [eval_eq hci rfl]; rfl) ?_
  -- the three stores
  have hl1 : (FREE : Int).toNat < (τ.glob.arrs "left").length := by
    rw [hlen, hb.lenLeft]; simp only [FREE]; omega
  have hil : (τ.loc "i").toNat < (τ.glob.arrs "left").length := by rw [hlen, hb.lenLeft]; omega
  have hfree : evalExpr (A "left" (Expr.lit FREE)) τ = .ok ((Mem.of σ.glob).left FREE) := by
    rw [eval_read rfl (by decide) hl1, ← hmem]; rfl
  refine WpD.seq_ok (.store rfl hfree (by rw [hi]; exact h0) hil rfl) fun τ₁ h₁ => ?_
  have hm₁ : Mem.of τ₁.glob =
      (Mem.of σ.glob).redirect (σ.loc "i", false) ((Mem.of σ.glob).left FREE) := by
    rw [← h₁, Graph.of_store_left (by rw [hi]; exact h0) hil, hmem, hi]
  have hlen₁ : ∀ b, (τ₁.glob.arrs b).length = (σ.glob.arrs b).length := by
    intro b; rw [← h₁, length_updArr_set, hlen]
  have hv₁ : τ₁.glob.vars = σ.glob.vars := by rw [← h₁]; exact hvars
  have hloc₁ : τ₁.loc = τ.loc := by rw [← h₁]; rfl
  have hmr₁ : τ₁.glob.arrs "mreach" = σ.glob.arrs "mreach" := by
    rw [← h₁, arrs_updArr_ne (by decide)]; exact harr _ (by decide)
  have hi₁ : τ₁.loc "i" = σ.loc "i" := by rw [hloc₁, hi]
  have hir : (τ₁.loc "i").toNat < (τ₁.glob.arrs "right").length := by
    rw [hlen₁, hb.lenRight]; omega
  refine WpD.seq_ok (.store rfl rfl (by rw [hi₁]; exact h0) hir rfl) fun τ₂ h₂ => ?_
  have hm₂ : Mem.of τ₂.glob = ((Mem.of σ.glob).redirect (σ.loc "i", false)
      ((Mem.of σ.glob).left FREE)).redirect (σ.loc "i", true) NIL := by
    rw [← h₂, Graph.of_store_right (by rw [hi₁]; exact h0) hir, hm₁, hi₁]
  have hlen₂ : ∀ b, (τ₂.glob.arrs b).length = (σ.glob.arrs b).length := by
    intro b; rw [← h₂, length_updArr_set, hlen₁]
  have hv₂ : τ₂.glob.vars = σ.glob.vars := by rw [← h₂]; exact hv₁
  have hloc₂ : τ₂.loc = τ.loc := by rw [← h₂]; exact hloc₁
  have hmr₂ : τ₂.glob.arrs "mreach" = σ.glob.arrs "mreach" := by
    rw [← h₂, arrs_updArr_ne (by decide)]; exact hmr₁
  have hi₂ : τ₂.loc "i" = σ.loc "i" := by rw [hloc₂, hi]
  have hl1' : (FREE : Int).toNat < (τ₂.glob.arrs "left").length := by
    rw [hlen₂, hb.lenLeft]; simp only [FREE]; omega
  refine .store rfl rfl (by decide) hl1' ?_
  have hm : Mem.of (τ₂.updArr "left" ((τ₂.glob.arrs "left").set (FREE : Int).toNat
      (τ₂.loc "i"))).glob = (Mem.of σ.glob).append (σ.loc "i") := by
    rw [Graph.of_store_left (by decide) hl1', hm₂, hi₂]
    rfl
  refine ⟨hb.of ?_ ?_ ?_ ?_, hm, ?_, ?_, ?_⟩
  · rw [hm]; exact Graph.WF.append hb.wf ⟨h0, hM⟩
  · rw [hm]
    intro x hx
    have : ((Mem.of σ.glob).append (σ.loc "i")).col = (Mem.of σ.glob).col := by simp [Mem.append]
    rw [this]
    exact hb.colOk x (by simpa [Mem.node, Mem.append] using hx)
  · simp [hv₂]
  · intro b; rw [length_updArr_set]; exact hlen₂ b
  · simp [hv₂]
  · rw [arrs_updArr_ne (by decide)]; exact hmr₂
  · intro y h1 h2; rw [loc_updArr, hloc₂]; exact hloc y h1 h2

end LHL.Conc.Programs.OnTheFlyGC
