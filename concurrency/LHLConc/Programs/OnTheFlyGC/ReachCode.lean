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
  What `reachCode a` computes: in array `a`, `1` on the reachable nodes
  and `0` on the others, leaving every other array and every global as
  they were, and every local but its two counters `rj`, `rr`.

  `reachCode_wp` is a derivation in the release's weakest-precondition
  calculus (`LHL.WP.WpD`, partial correctness), so `LHL.WP.sound` turns it
  into Core's `Safe`, the premise of the atomic blocks containing the
  code.  The loop invariants: the first two loops fill `a` (`fill_wp`);
  each marking round keeps the marks `0`/`1` and on reachable nodes only
  (`MarkInv`), and marks both successors of every node marked when it
  began (`round_wp`); after `r` rounds every node a path of at most `r`
  edges reaches is marked (`rounds_wp`), and `M` edges suffice
  (`ReachGraph.reachIn_of_reachable`).

  Leanified's `ReachCode.lean` builds one run and appeals to determinism,
  and proves apart that a run exists (an aborting atomic block there); in
  the release an atomic block with no terminating run waits, and `Safe`
  is about the runs that end, so the invariants are all that is needed.
-/
import LHLConc.Programs.OnTheFlyGC.ReachGraph
import LHL.WP.WPHelpers

namespace LHL.Conc.Programs.OnTheFlyGC.ReachCode

open LHL LHL.Conc LHL.WP
open Graph (Mem Reachable cellN)
open ReachGraph (ReachIn)

open Classical in
/-- The marks `reachCode` leaves: `1` on the reachable nodes, `0` elsewhere. -/
noncomputable def reachMarks (γ : GlobalState) : List Int :=
  List.ofFn (n := (γ.vars "M").toNat) fun j => if Reachable (Mem.of γ) j then 1 else 0

/-- The shared state `reachCode a` ends in: the marks in `a`. -/
noncomputable def reachGlob (a : GAVar) (γ : GlobalState) : GlobalState :=
  { γ with arrs := upd γ.arrs a (reachMarks γ) }

/-- Cell `k` of `a` in `τ`, the release's normal form. -/
abbrev mk (a : GAVar) (τ : State) (k : Int) : Int := (τ.glob.arrs a)[k.toNat]?.getD 0

/-- What `reachCode a` keeps of the state `σ` it starts in. -/
def RF (a : GAVar) (σ τ : State) : Prop :=
  τ.glob.vars = σ.glob.vars ∧ (∀ b, b ≠ a → τ.glob.arrs b = σ.glob.arrs b) ∧
    (τ.glob.arrs a).length = (σ.glob.vars "M").toNat ∧
    ∀ y : Var, y ≠ "rj" → y ≠ "rr" → τ.loc y = σ.loc y

/-! ## Small facts -/

@[simp] theorem loc_updArr {τ : State} {b : GAVar} {l : List Int} : (τ.updArr b l).loc = τ.loc :=
  rfl

@[simp] theorem glob_updLocal {τ : State} {x : Var} {v : Int} : (τ.updLocal x v).glob = τ.glob :=
  rfl

@[simp] theorem loc_updLocal {τ : State} {x : Var} {v : Int} :
    (τ.updLocal x v).loc = upd τ.loc x v := rfl

theorem getD_set {l : List Int} {j k v : Int} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hjl : j.toNat < l.length) :
    (l.set j.toNat v)[k.toNat]?.getD 0 = if k = j then v else l[k.toNat]?.getD 0 := by
  rw [List.getElem?_set]
  by_cases h : k = j
  · subst h; simp [hjl]
  · have : ¬ j.toNat = k.toNat := by omega
    simp [this, h]

theorem RF.lassign {a : GAVar} {σ τ : State} {x : Var} {v : Int} (h : RF a σ τ)
    (hx : x = "rj" ∨ x = "rr") : RF a σ (τ.updLocal x v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun y hj hr => ?_⟩
  have hyx : y ≠ x := by rcases hx with rfl | rfl <;> assumption
  simp [State.updLocal, upd, hyx, h4 y hj hr]

theorem RF.store {a : GAVar} {σ τ : State} {j v : Int} (h : RF a σ τ) :
    RF a σ (τ.updArr a ((τ.glob.arrs a).set j.toNat v)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun b hb => ?_, ?_, h4⟩
  · simp [State.updArr, upd, hb, h2 b hb]
  · simp [State.updArr, upd, h3]

theorem RF.M {a : GAVar} {σ τ : State} (h : RF a σ τ) : τ.glob.vars "M" = σ.glob.vars "M" := by
  rw [h.1]

theorem mk_store {a : GAVar} {τ : State} {j v k : Int} (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hjl : j.toNat < (τ.glob.arrs a).length) :
    mk a (τ.updArr a ((τ.glob.arrs a).set j.toNat v)) k = if k = j then v else mk a τ k := by
  simp only [mk, State.updArr, upd, ite_true]
  exact getD_set hj hk hjl

theorem mk_updLocal {a : GAVar} {τ : State} {x : Var} {v k : Int} :
    mk a (τ.updLocal x v) k = mk a τ k := rfl

theorem eval_lt_rj {τ : State} {e : Expr} {B : Int} (he : evalExpr e τ = .ok B) :
    evalBExpr (V "rj" <? e) τ = .ok (decide (τ.loc "rj" < B)) := by
  simp [evalBExpr, evalExpr, he, IntCmpOp.apply]

theorem eval_lt_rr {τ : State} {e : Expr} {B : Int} (he : evalExpr e τ = .ok B) :
    evalBExpr (V "rr" <? e) τ = .ok (decide (τ.loc "rr" < B)) := by
  simp [evalBExpr, evalExpr, he, IntCmpOp.apply]

theorem eval_incr {τ : State} {x : Var} :
    evalExpr (V x + 1) τ = .ok (τ.loc x + 1) := rfl

/-- A successor array, read at a node, in a state `reachCode a` reached. -/
theorem eval_succ {a : GAVar} {σ τ : State} (h : RF a σ τ) {b : GAVar} (hba : b ≠ a)
    (hlen : (σ.glob.arrs b).length = (σ.glob.vars "M").toNat) {j : Int} (hj : 0 ≤ j)
    (hjM : j < σ.glob.vars "M") {e : Expr} (he : evalExpr e τ = .ok j) :
    evalExpr (A b e) τ = .ok (cellN σ.glob b j) := by
  rw [LHL.Lib.evalExpr_aread_of_lt he hj (by rw [h.2.1 b hba]; omega), h.2.1 b hba]
  simp [cellN, hj]

/-! ## The fill loops -/

/-- `while rj < bnd do (a[rj] := val; rj := rj + 1)` from `rj = 0`, `bnd`
    evaluating to `B ≤ M`: `val` in cells `0 … B-1`, the rest as before. -/
theorem fill_wp {F : ProcTable} {Γ : Contracts} {a : GAVar} {σ τ₀ : State} {bnd val : Expr}
    {B v : Int} (f : Int → Int) (hB : 0 ≤ B) (hBM : B ≤ σ.glob.vars "M")
    (hbnd : ∀ τ, RF a σ τ → evalExpr bnd τ = .ok B) (hval : ∀ τ, evalExpr val τ = .ok v)
    (h₀ : RF a σ τ₀) (hj₀ : τ₀.loc "rj" = 0)
    (hf : ∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = f k) :
    WpD F Γ (WHILE (V "rj" <? bnd) (a⟦V "rj"⟧ ::= val ;; "rj" ::= V "rj" + 1))
      (okOnly fun τ => RF a σ τ ∧ ∀ k, 0 ≤ k → k < σ.glob.vars "M" →
        mk a τ k = if k < B then v else f k) τ₀ := by
  refine WpD.whileDo (fun τ => RF a σ τ ∧ 0 ≤ τ.loc "rj" ∧ τ.loc "rj" ≤ B ∧
      ∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ k = if k < τ.loc "rj" then v else f k)
    ⟨h₀, by omega, by omega, fun k hk hkM => by rw [hf k hk hkM, hj₀, ite_eq_right (by omega)]⟩
    (fun τ ⟨hr, _⟩ => ⟨_, eval_lt_rj (hbnd τ hr)⟩) (fun τ ⟨hr, hj0, hjB, hc⟩ hg => ?_)
    (fun τ ⟨hr, hj0, hjB, hc⟩ hg => ?_)
  · rw [eval_lt_rj (hbnd τ hr)] at hg
    have hjB' : τ.loc "rj" < B := by simpa using hg
    have hjl : (τ.loc "rj").toNat < (τ.glob.arrs a).length := by rw [hr.2.2.1]; omega
    rw [onOk_okOnly]
    refine WpD.seq_ok (.store rfl (hval τ) hj0 hjl rfl) fun τ₁ h₁ => ?_
    subst h₁
    refine .lassign eval_incr ?_
    refine ⟨hr.store.lassign (.inl rfl), ?_, ?_, fun k hk hkM => ?_⟩
    · simp [upd]; omega
    · simp [upd]; omega
    · simp only [mk_updLocal]
      rw [mk_store hj0 hk hjl, hc k hk hkM]
      simp only [loc_updLocal, loc_updArr, upd, ite_true]
      by_cases hkj : k = τ.loc "rj"
      · simp [hkj]; omega
      · by_cases hlt : k < τ.loc "rj"
        · simp [hkj, hlt, show k < τ.loc "rj" + 1 by omega]
        · simp [hkj, hlt, show ¬ k < τ.loc "rj" + 1 by omega]
  · rw [eval_lt_rj (hbnd τ hr)] at hg
    have hjB' : τ.loc "rj" = B := by simp at hg; omega
    exact ⟨hr, fun k hk hkM => by rw [hc k hk hkM, hjB']⟩

/-! ## The marking rounds -/

/-- The marks between steps of the rounds: each `0` or `1`, and only
    reachable nodes marked. -/
def MarkInv (a : GAVar) (σ τ : State) : Prop :=
  ∀ k, 0 ≤ k → k < σ.glob.vars "M" →
    (mk a τ k = 0 ∨ mk a τ k = 1) ∧ (mk a τ k = 1 → Reachable (Mem.of σ.glob) k)

theorem MarkInv.set_one {a : GAVar} {σ τ : State} (h : MarkInv a σ τ) (hr : RF a σ τ) {p : Int}
    (hp : 0 ≤ p) (hpM : p < σ.glob.vars "M") (hreach : Reachable (Mem.of σ.glob) p) :
    MarkInv a σ (τ.updArr a ((τ.glob.arrs a).set p.toNat 1)) := by
  have hpl : p.toNat < (τ.glob.arrs a).length := by rw [hr.2.2.1]; omega
  intro k hk hkM
  rw [mk_store hp hk hpl]
  by_cases hkp : k = p
  · subst hkp; simp [hreach]
  · simp only [hkp, ite_false]; exact h k hk hkM

theorem mk_store_one {a : GAVar} {τ : State} {p k : Int} (hp : 0 ≤ p) (hk : 0 ≤ k)
    (hpl : p.toNat < (τ.glob.arrs a).length) :
    mk a (τ.updArr a ((τ.glob.arrs a).set p.toNat 1)) k = 1 ↔ k = p ∨ mk a τ k = 1 := by
  rw [mk_store hp hk hpl]
  by_cases h : k = p <;> simp [h]

theorem succ_facts {σ : State} (hwf : (Mem.of σ.glob).WF) {j : Int} (hj : 0 ≤ j)
    (hjM : j < σ.glob.vars "M") :
    (0 ≤ cellN σ.glob "left" j ∧ cellN σ.glob "left" j < σ.glob.vars "M") ∧
      (0 ≤ cellN σ.glob "right" j ∧ cellN σ.glob "right" j < σ.glob.vars "M") :=
  hwf.2.2 j ⟨hj, hjM⟩

theorem reach_succ {σ : State} {j : Int} (b : Bool) (h : Reachable (Mem.of σ.glob) j) :
    Reachable (Mem.of σ.glob) (if b then cellN σ.glob "right" j else cellN σ.glob "left" j) :=
  Reachable.step b h

/-- One round, the inner loop: from `rj = 0` with marks `τ₀`'s it ends with
    the marks still `MarkInv`, every mark of `τ₀` kept, and both successors
    of every node marked in `τ₀` marked. -/
theorem round_wp {F : ProcTable} {Γ : Contracts} {a : GAVar} {σ τ₀ : State}
    (hl : a ≠ "left") (hr : a ≠ "right") (hwf : (Mem.of σ.glob).WF)
    (hlen : (σ.glob.arrs "left").length = (σ.glob.vars "M").toNat ∧
      (σ.glob.arrs "right").length = (σ.glob.vars "M").toNat)
    (h₀ : RF a σ τ₀) (hj₀ : τ₀.loc "rj" = 0) (hm₀ : MarkInv a σ τ₀) :
    WpD F Γ (WHILE (V "rj" <? M) (
        WHEN (A a (V "rj") ==? 1) (
          a⟦A "left" (V "rj")⟧ ::= 1 ;;
          a⟦A "right" (V "rj")⟧ ::= 1) ;;
        "rj" ::= V "rj" + 1))
      (okOnly fun τ => RF a σ τ ∧ τ.loc "rr" = τ₀.loc "rr" ∧ MarkInv a σ τ ∧
        (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ k = 1) ∧
        (∀ i, 0 ≤ i → i < σ.glob.vars "M" → mk a τ₀ i = 1 →
          mk a τ (cellN σ.glob "left" i) = 1 ∧ mk a τ (cellN σ.glob "right" i) = 1)) τ₀ := by
  have hM : ∀ τ, RF a σ τ → evalExpr M τ = .ok (σ.glob.vars "M") := fun τ h => by
    show Except.ok (τ.glob.vars "M") = _; rw [h.M]
  refine WpD.whileDo (fun τ => RF a σ τ ∧ τ.loc "rr" = τ₀.loc "rr" ∧ 0 ≤ τ.loc "rj" ∧
      τ.loc "rj" ≤ σ.glob.vars "M" ∧ MarkInv a σ τ ∧
      (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ k = 1) ∧
      (∀ i, 0 ≤ i → i < τ.loc "rj" → mk a τ₀ i = 1 →
        mk a τ (cellN σ.glob "left" i) = 1 ∧ mk a τ (cellN σ.glob "right" i) = 1))
    ⟨h₀, rfl, by omega, by have := hwf.1; have := hwf.2.1; simp only [Mem.of] at *; omega,
      hm₀, fun _ _ _ h => h, fun i hi hij => absurd hij (by omega)⟩
    (fun τ ⟨hrf, _⟩ => ⟨_, eval_lt_rj (hM τ hrf)⟩)
    (fun τ ⟨hrf, hrr, hj0, hjM, hinv, hmono, hprop⟩ hg => ?_)
    (fun τ ⟨hrf, hrr, hj0, hjM, hinv, hmono, hprop⟩ hg => ?_)
  · rw [eval_lt_rj (hM τ hrf)] at hg
    have hg : τ.loc "rj" < σ.glob.vars "M" := by simpa using hg
    have hjl : (τ.loc "rj").toNat < (τ.glob.arrs a).length := by rw [hrf.2.2.1]; omega
    rw [onOk_okOnly]
    -- the increment, from any state the test's branch leaves
    have hinc : ∀ τ₁ : State, RF a σ τ₁ → τ₁.loc "rj" = τ.loc "rj" → τ₁.loc "rr" = τ₀.loc "rr" →
        MarkInv a σ τ₁ → (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ₁ k = 1) →
        (∀ i, 0 ≤ i → i ≤ τ.loc "rj" → mk a τ₀ i = 1 →
          mk a τ₁ (cellN σ.glob "left" i) = 1 ∧ mk a τ₁ (cellN σ.glob "right" i) = 1) →
        WpD F Γ ("rj" ::= V "rj" + 1) (okOnly fun τ => RF a σ τ ∧ τ.loc "rr" = τ₀.loc "rr" ∧
          0 ≤ τ.loc "rj" ∧ τ.loc "rj" ≤ σ.glob.vars "M" ∧ MarkInv a σ τ ∧
          (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ k = 1) ∧
          (∀ i, 0 ≤ i → i < τ.loc "rj" → mk a τ₀ i = 1 →
            mk a τ (cellN σ.glob "left" i) = 1 ∧ mk a τ (cellN σ.glob "right" i) = 1)) τ₁ := by
      intro τ₁ h1 hj1 hr1 hi1 hm1 hp1
      refine .lassign eval_incr ⟨h1.lassign (.inl rfl), ?_, ?_, ?_, hi1, hm1, ?_⟩
      · simp [upd, hr1]
      · simp [upd]; omega
      · simp [upd]; omega
      · intro i hi hij
        simp only [State.updLocal, upd, ite_true] at hij
        exact hp1 i hi (by omega)
    have hrd : evalExpr (A a (V "rj")) τ = .ok (mk a τ (τ.loc "rj")) :=
      LHL.Lib.evalExpr_aread_of_lt rfl hj0 hjl
    have hguard : evalBExpr (A a (V "rj") ==? 1) τ = .ok (decide (mk a τ (τ.loc "rj") = 1)) := by
      simp only [evalBExpr, hrd]; rfl
    refine WpD.seq_ok (P := fun τ₁ => RF a σ τ₁ ∧ τ₁.loc "rj" = τ.loc "rj" ∧
        τ₁.loc "rr" = τ₀.loc "rr" ∧ MarkInv a σ τ₁ ∧
        (∀ k, 0 ≤ k → k < σ.glob.vars "M" → mk a τ₀ k = 1 → mk a τ₁ k = 1) ∧
        (∀ i, 0 ≤ i → i ≤ τ.loc "rj" → mk a τ₀ i = 1 →
          mk a τ₁ (cellN σ.glob "left" i) = 1 ∧ mk a τ₁ (cellN σ.glob "right" i) = 1))
      ?_ fun τ₁ ⟨h1, hj1, hr1, hi1, hm1, hp1⟩ => hinc τ₁ h1 hj1 hr1 hi1 hm1 hp1
    by_cases hc : mk a τ (τ.loc "rj") = 1
    · -- marked: mark both successors
      refine .ite_true (by rw [hguard]; simp [hc]) ?_
      obtain ⟨⟨hl0, hl1⟩, ⟨hr0, hr1⟩⟩ := succ_facts hwf hj0 hg
      have hreach := (hinv _ hj0 hg).2 hc
      have hinv₁ := hinv.set_one hrf hl0 hl1 (reach_succ false hreach)
      have hrf₁ := hrf.store (j := cellN σ.glob "left" (τ.loc "rj")) (v := 1)
      have hinv₂ := hinv₁.set_one hrf₁ hr0 hr1 (reach_succ true hreach)
      have hll : (cellN σ.glob "left" (τ.loc "rj")).toNat < (τ.glob.arrs a).length := by
        rw [hrf.2.2.1]; omega
      refine WpD.seq_ok (.store (eval_succ hrf (Ne.symm hl) hlen.1 hj0 hg rfl) rfl hl0 hll rfl)
        fun τ₁ h₁ => ?_
      subst h₁
      have hrl : (cellN σ.glob "right" (τ.loc "rj")).toNat <
          ((τ.updArr a ((τ.glob.arrs a).set (cellN σ.glob "left" (τ.loc "rj")).toNat 1)).glob.arrs
            a).length := by rw [hrf₁.2.2.1]; omega
      refine .store (eval_succ hrf₁ (Ne.symm hr) hlen.2 hj0 hg rfl) rfl hr0 hrl ?_
      refine ⟨hrf₁.store, rfl, hrr, hinv₂, fun k hk hkM h1 => ?_, fun i hi hij h1 => ?_⟩
      · rw [mk_store_one hr0 hk hrl, mk_store_one hl0 hk hll]
        exact .inr (.inr (hmono k hk hkM h1))
      · obtain ⟨⟨hil0, -⟩, ⟨hir0, -⟩⟩ := succ_facts hwf hi (by omega)
        rw [mk_store_one hr0 hil0 hrl, mk_store_one hl0 hil0 hll, mk_store_one hr0 hir0 hrl,
          mk_store_one hl0 hir0 hll]
        by_cases hij' : i < τ.loc "rj"
        · obtain ⟨h1l, h1r⟩ := hprop i hi hij' h1
          exact ⟨.inr (.inr h1l), .inr (.inr h1r)⟩
        · have : i = τ.loc "rj" := by omega
          subst this
          exact ⟨.inr (.inl rfl), .inl rfl⟩
    · refine .ite_false (by rw [hguard]; simp [hc]) (.skip ⟨hrf, rfl, hrr, hinv, hmono, ?_⟩)
      intro i hi hij h1
      by_cases hij' : i < τ.loc "rj"
      · exact hprop i hi hij' h1
      · have : i = τ.loc "rj" := by omega
        subst this
        exact absurd (hmono _ hi hg h1) hc
  · rw [eval_lt_rj (hM τ hrf)] at hg
    have hjM' : τ.loc "rj" = σ.glob.vars "M" := by simp at hg; omega
    exact ⟨hrf, hrr, hinv, hmono, fun i hi hiM h1 => hprop i hi (by omega) h1⟩

/-- The rounds: from marks on exactly the roots, `rr = 0`, they end with
    every node a path of at most `M` edges reaches marked. -/
theorem rounds_wp {F : ProcTable} {Γ : Contracts} {a : GAVar} {σ τ₀ : State}
    (hl : a ≠ "left") (hr : a ≠ "right") (hwf : (Mem.of σ.glob).WF)
    (hlen : (σ.glob.arrs "left").length = (σ.glob.vars "M").toNat ∧
      (σ.glob.arrs "right").length = (σ.glob.vars "M").toNat)
    (h₀ : RF a σ τ₀) (hr₀ : τ₀.loc "rr" = 0) (hm₀ : MarkInv a σ τ₀)
    (hc₀ : ∀ k, ReachIn (Mem.of σ.glob) 0 k → mk a τ₀ k = 1) :
    WpD F Γ (WHILE (V "rr" <? M) (
        "rj" ::= 0 ;;
        WHILE (V "rj" <? M) (
          WHEN (A a (V "rj") ==? 1) (
            a⟦A "left" (V "rj")⟧ ::= 1 ;;
            a⟦A "right" (V "rj")⟧ ::= 1) ;;
          "rj" ::= V "rj" + 1) ;;
        "rr" ::= V "rr" + 1))
      (okOnly fun τ => RF a σ τ ∧ MarkInv a σ τ ∧
        ∀ k, ReachIn (Mem.of σ.glob) (σ.glob.vars "M").toNat k → mk a τ k = 1) τ₀ := by
  have hM : ∀ τ, RF a σ τ → evalExpr M τ = .ok (σ.glob.vars "M") := fun τ h => by
    show Except.ok (τ.glob.vars "M") = _; rw [h.M]
  refine WpD.whileDo (fun τ => RF a σ τ ∧ 0 ≤ τ.loc "rr" ∧ τ.loc "rr" ≤ σ.glob.vars "M" ∧
      MarkInv a σ τ ∧ ∀ k, ReachIn (Mem.of σ.glob) (τ.loc "rr").toNat k → mk a τ k = 1)
    ⟨h₀, by omega, by have := hwf.1; have := hwf.2.1; simp only [Mem.of] at *; omega, hm₀,
      by rw [hr₀]; exact hc₀⟩
    (fun τ ⟨hrf, _⟩ => ⟨_, eval_lt_rr (hM τ hrf)⟩)
    (fun τ ⟨hrf, hr0, hrM, hinv, hcomp⟩ hg => ?_)
    (fun τ ⟨hrf, hr0, hrM, hinv, hcomp⟩ hg => ?_)
  · rw [eval_lt_rr (hM τ hrf)] at hg
    have hg : τ.loc "rr" < σ.glob.vars "M" := by simpa using hg
    rw [onOk_okOnly]
    refine WpD.seq_ok (.lassign rfl rfl) fun τ₁ h₁ => ?_
    subst h₁
    have hrf₁ := hrf.lassign (x := "rj") (v := 0) (.inl rfl)
    have hrr₁ : (τ.updLocal "rj" 0).loc "rr" = τ.loc "rr" := by simp [upd]
    refine WpD.seq_ok (round_wp hl hr hwf hlen hrf₁ (by simp [upd]) hinv)
      fun τ₂ ⟨hrf₂, hrr₂, hinv₂, hmono, hprop⟩ => ?_
    refine .lassign eval_incr ⟨hrf₂.lassign (.inr rfl), ?_, ?_, hinv₂, fun k hk => ?_⟩
    · simp [upd]; omega
    · simp [upd]; omega
    · simp only [mk_updLocal]
      simp only [State.updLocal, upd, ite_true] at hk
      rw [hrr₂, hrr₁, show (τ.loc "rr" + 1).toNat = (τ.loc "rr").toNat + 1 by omega] at hk
      rcases hk with hk | ⟨i, b, hi, rfl⟩
      · have hn := ReachGraph.reachable_node hwf hk.reachable
        exact hmono k hn.1 hn.2 (hcomp k hk)
      · have hn := ReachGraph.reachable_node hwf hi.reachable
        obtain ⟨hpl, hpr⟩ := hprop i hn.1 hn.2 (hcomp i hi)
        cases b
        · exact hpl
        · exact hpr
  · rw [eval_lt_rr (hM τ hrf)] at hg
    have hrM' : τ.loc "rr" = σ.glob.vars "M" := by simp at hg; omega
    exact ⟨hrf, hinv, by rw [← hrM']; exact hcomp⟩

/-- Marks that are `MarkInv` and mark every node a path of at most `M` edges
    reaches are `reachMarks`. -/
theorem marks_eq {a : GAVar} {σ τ : State} (hwf : (Mem.of σ.glob).WF) (hrf : RF a σ τ)
    (hinv : MarkInv a σ τ)
    (hcomp : ∀ k, ReachIn (Mem.of σ.glob) (σ.glob.vars "M").toNat k → mk a τ k = 1) :
    τ.glob.arrs a = reachMarks σ.glob := by
  apply List.ext_getElem (by simp [reachMarks, hrf.2.2.1])
  intro i hi _
  simp only [reachMarks, List.getElem_ofFn]
  have hmk : mk a τ (i : Int) = (τ.glob.arrs a)[i] := by simp [mk, hi]
  have hiM : (i : Int) < σ.glob.vars "M" := by have := hrf.2.2.1; omega
  rw [← hmk]
  by_cases hreach : Reachable (Mem.of σ.glob) (i : Int)
  · rw [ite_eq_left hreach]
    exact hcomp _ (ReachGraph.reachIn_of_reachable hwf hreach)
  · rw [ite_eq_right hreach]
    rcases (hinv i (by omega) hiM).1 with h | h
    · exact h
    · exact absurd ((hinv i (by omega) hiM).2 h) hreach

/-! ## The whole code -/

/-- **What `reachCode a` computes.**  From a well-formed memory whose
    `left`, `right` and `a` have `M` cells, every run that ends falls
    through with the marks in `a` (`reachGlob`), every other local as it
    was. -/
theorem reachCode_wp {F : ProcTable} {Γ : Contracts} {a : GAVar} {σ : State}
    (hl : a ≠ "left") (hr : a ≠ "right") (hwf : (Mem.of σ.glob).WF)
    (hlen : (σ.glob.arrs "left").length = (σ.glob.vars "M").toNat ∧
      (σ.glob.arrs "right").length = (σ.glob.vars "M").toNat ∧
      (σ.glob.arrs a).length = (σ.glob.vars "M").toNat) :
    WpD F Γ (reachCode a) (okOnly fun τ => τ.glob = reachGlob a σ.glob ∧
      ∀ y : Var, y ≠ "rj" → y ≠ "rr" → τ.loc y = σ.loc y) σ := by
  have hR2 : 2 ≤ σ.glob.vars "R" := hwf.1
  have hRM : σ.glob.vars "R" ≤ σ.glob.vars "M" := hwf.2.1
  have hrf₀ : RF a σ σ := ⟨rfl, fun _ _ => rfl, hlen.2.2, fun _ _ _ => rfl⟩
  have hM : ∀ τ, RF a σ τ → evalExpr M τ = .ok (σ.glob.vars "M") := fun τ h => by
    show Except.ok (τ.glob.vars "M") = _; rw [h.M]
  have hR : ∀ τ, RF a σ τ → evalExpr R τ = .ok (σ.glob.vars "R") := fun τ h => by
    show Except.ok (τ.glob.vars "R") = _; rw [h.1]
  unfold reachCode
  refine WpD.seq_ok (.lassign rfl rfl) fun τ₁ h₁ => ?_
  subst h₁
  refine WpD.seq_ok (fill_wp (fun k => mk a σ k) (by omega) (Int.le_refl _) hM (fun _ => rfl)
    (hrf₀.lassign (.inl rfl)) (by simp [upd]) (fun _ _ _ => rfl))
    fun τ₂ ⟨hrf₂, hc₂⟩ => ?_
  refine WpD.seq_ok (.lassign rfl rfl) fun τ₃ h₃ => ?_
  subst h₃
  refine WpD.seq_ok (fill_wp (fun k => if k < σ.glob.vars "M" then 0 else mk a σ k) (by omega)
    hRM hR (fun _ => rfl) (hrf₂.lassign (.inl rfl)) (by simp [upd])
    (fun k hk hkM => hc₂ k hk hkM)) fun τ₄ ⟨hrf₄, hc₄⟩ => ?_
  have hmk₄ : ∀ k, 0 ≤ k → k < σ.glob.vars "M" →
      mk a τ₄ k = if k < σ.glob.vars "R" then 1 else 0 := fun k hk hkM => by
    simp [hc₄ k hk hkM, hkM]
  refine WpD.seq_ok (.lassign rfl rfl) fun τ₅ h₅ => ?_
  subst h₅
  have hinv₅ : MarkInv a σ (τ₄.updLocal "rr" 0) := by
    intro k hk hkM
    simp only [mk_updLocal, hmk₄ k hk hkM]
    refine ⟨by split <;> simp, fun h1 => ?_⟩
    split at h1
    · exact .root ⟨hk, by assumption⟩
    · simp at h1
  refine (rounds_wp hl hr hwf ⟨hlen.1, hlen.2.1⟩ (hrf₄.lassign (.inr rfl))
    (by simp [upd]) hinv₅ fun k ⟨hk0, hkR⟩ => ?_).okOnly_mono ?_
  · simp only [mk_updLocal, hmk₄ k hk0 (by simp only [Mem.of] at hkR; omega)]
    rw [ite_eq_left (by simpa only [Mem.of] using hkR)]
  · rintro τ ⟨hrf, hinv, hcomp⟩
    refine ⟨?_, hrf.2.2.2⟩
    have hm := marks_eq hwf hrf hinv hcomp
    obtain ⟨hv, ha, -, -⟩ := hrf
    simp only [reachGlob]
    cases hτ : τ.glob with
    | mk vs as =>
      rw [hτ] at hv ha hm
      simp only at hv ha hm
      subst hv
      congr 1
      funext b
      by_cases hb : b = a
      · subst hb; simp [upd, hm]
      · simp [upd, hb, ha b hb]

end LHL.Conc.Programs.OnTheFlyGC.ReachCode
