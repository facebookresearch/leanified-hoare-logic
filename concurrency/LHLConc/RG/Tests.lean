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
  Smoke tests of the rely-guarantee rules, each a whole program proved
  down to `CHolds` by `Triple.cholds`.

  1. `disjoint`: `x := 1 ∥ y := 2`, two threads with disjoint footprints;
     each relies on the other leaving its variable alone.
  2. `Returned`: `y := call twice(x)` with `twice(v) = return v + v`,
     a value through `retv` and `x := call` (`Triple.lcall`).
  3. `locked`: two threads incrementing `x` under a lock `m`
     (`LOCK m ;;; x := x + 1 ;;; UNLOCK m`, Leanified's mutex counter,
     `rg-design.md` §7.1), with a ghost: who holds the lock, and each
     thread's contribution.  Both threads run the same code, proved once
     for `b : Bool` (`Triple.par_bool`).
-/
import LHLConc.RG
import LHLConc.Notation

namespace LHL.Conc.RG.Tests

open LHL LHL.Conc LHL.Conc.RG

/-! ## 1. Disjoint footprints -/

namespace Disjoint

def prog : CProgram where
  ints := ["x", "y"]
  arrays := []
  procs := []
  locals := []
  main := CMD (G "x" ::= 1) ∥ CMD (G "y" ::= 2)

def spec : CSpec := ⟨fun _ => True, fun _ σ => σ.gv "x" = 1 ∧ σ.gv "y" = 2⟩

/-- A step that leaves the global `v` alone. -/
def Same (v : GVar) : Act Unit := Act.varSame v

theorem thread_rg (v w : GVar) (n : Int) (hvw : w ≠ v) :
    Triple prog.table RGTable.empty (Same v) (Same w) (fun _ _ => True)
      (CMD (G v ::= .lit n)) (fun _ σ => σ.gv v = n) (fun _ _ σ => σ.gv v = n) := by
  refine Triple.gassign (Stable.const _) fun g σ _ => ⟨n, rfl, g, .of_gu ?_, ?_⟩
  · rg_simp [Same, Act.varSame, hvw]
  · rg_simp

theorem main_rg (σ₀ : State) :
    Triple prog.table RGTable.empty ⊥ ⊤ (fun (_ : Unit) _ => True) prog.main
      (fun _ => spec.post σ₀) (fun _ _ => spec.post σ₀) := by
  refine Triple.par (thread_rg "x" "y" 1 (by decide)) (thread_rg "y" "x" 2 (by decide))
    ?_ ?_ (Act.bot_sup_le (Act.le_refl _)) (Act.bot_sup_le (Act.le_refl _))
    (fun _ _ _ _ _ => trivial) Stable.bot (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ h₁ h₂ => ⟨h₁, h₂⟩)
  · intro _ σ _ γ' h hr; rg_simp [Same] at h hr ⊢; rw [hr]; exact h
  · intro _ σ _ γ' h hr; rg_simp [Same] at h hr ⊢; rw [hr]; exact h

theorem correct : CHolds spec prog :=
  Triple.cholds Valid.empty (fun _ (_ : Unit) _ => True) (fun _ _ _ => ⟨(), trivial⟩)
    (fun σ₀ _ _ => main_rg σ₀)

end Disjoint

/-! ## 2. A returned value -/

namespace Returned

def twice : Proc := { params := ["v"], locals := [], body := RETURN (V "v" + V "v") }

def prog : CProgram where
  ints := ["x"]
  arrays := []
  procs := [("twice", twice)]
  locals := ["y"]
  main := CMD ("y" ::= CALL "twice" [G "x"])

def spec : CSpec := ⟨fun _ => True, fun σ₀ σ => σ.lv "y" = 2 * σ₀.gv "x"⟩

/-- `twice` on `v₀`: under any rely that keeps nothing in particular, it
    returns `v₀ + v₀` (its result is a local, which no rely touches). -/
def twiceSpec (v₀ : Int) : BodySpec Unit where
  rely := ⊤
  guar := ⊥
  pre := fun _ σ => σ.lv "v" = v₀
  post := fun mv _ _ => mv = some (v₀ + v₀)

def Γ : RGTable Unit := fun p S => p = "twice" ∧ ∃ v₀, S = twiceSpec v₀

theorem twice_rg (v₀ : Int) :
    Triple prog.table Γ ⊤ ⊥ (twiceSpec v₀).pre twice.body.toC ((twiceSpec v₀).post none)
      (twiceSpec v₀).post := by
  refine Triple.retv (fun _ _ _ _ h _ => h) (fun _ => Stable.const _) fun g σ hv => ⟨v₀ + v₀, ?_, rfl⟩
  rg_simp [twiceSpec, evalExpr, IntBinOp.apply] at hv ⊢; rw [hv]

theorem Γ_valid : Valid prog.table Γ := by
  rintro p S ⟨rfl, v₀, rfl⟩
  exact ⟨twice, rfl, fun _ => Stable.const _, twice_rg v₀⟩

theorem correct : CHolds spec prog := by
  refine Triple.cholds (Rl := ⊥) (Gu := ⊤) Γ_valid (fun σ₀ _ σ => σ.gv "x" = σ₀.gv "x")
    (fun _ _ _ => ⟨(), rfl⟩) fun σ₀ _ _ => ?_
  refine Triple.lcall Stable.bot fun g σ hx => ?_
  refine ⟨[σ.gv "x"], twice, twiceSpec (σ.gv "x"), rfl, rfl, ⟨rfl, _, rfl⟩, ?_⟩
  refine CallOK.intro (by rg_simp [twiceSpec, twice]) (Act.le_top _) (Act.bot_le _) fun mv g' τ hmv => ?_
  simp only [twiceSpec] at hmv
  subst hmv
  rg_simp [spec] at hx ⊢
  omega

end Returned

/-! ## 3. Two threads under a lock -/

namespace Locked

def thread : CCmd := LOCK "m" ;;; CMD (G "x" ::= G "x" + 1) ;;; UNLOCK "m"

def prog : CProgram where
  ints := ["m", "x"]
  arrays := []
  procs := []
  locals := []
  main := thread ∥ thread

/-- From a free lock, both increments happen. -/
def spec : CSpec := ⟨fun σ => σ.gv "m" = 0, fun σ₀ σ => σ.gv "x" = σ₀.gv "x" + 2⟩

/-- The ghost: who holds the lock (`none`: nobody), and each thread's
    contribution so far (`false`'s, `true`'s). -/
structure Gh where
  holder : Option Bool
  d₀ : Int
  d₁ : Int

def Gh.d (g : Gh) : Bool → Int
  | false => g.d₀
  | true => g.d₁

def Gh.setD (g : Gh) : Bool → Int → Gh
  | false, v => { g with d₀ := v }
  | true, v => { g with d₁ := v }

@[simp] theorem Gh.d_setD_self (g : Gh) (b : Bool) (v : Int) : (g.setD b v).d b = v := by
  cases b <;> rfl
@[simp] theorem Gh.d_setD_other (g : Gh) (b : Bool) (v : Int) : (g.setD b v).d (!b) = g.d (!b) := by
  cases b <;> rfl
@[simp] theorem Gh.holder_setD (g : Gh) (b : Bool) (v : Int) : (g.setD b v).holder = g.holder := by
  cases b <;> rfl

/-- The invariant, `x₀` the entry value of `x`: the lock is held exactly
    when the ghost names a holder, and `x` is `x₀` plus the
    contributions. -/
def Inv (x₀ : Int) (g : Gh) (γ : GlobalState) : Prop :=
  (γ.gv "m" = 0 ↔ g.holder = none) ∧ γ.gv "x" = x₀ + g.d₀ + g.d₁

/-- Thread `b`'s guarantee: the other's contribution stays; while the
    other holds the lock, nothing changes; nobody else is made holder;
    the invariant is kept. -/
def Gu (x₀ : Int) (b : Bool) : Act Gh := fun g γ g' γ' =>
  g'.d (!b) = g.d (!b) ∧
    (g.holder = some (!b) → g'.holder = some (!b) ∧ γ' = γ) ∧
    (g.holder ≠ some (!b) → g'.holder ≠ some (!b)) ∧
    (Inv x₀ g γ → Inv x₀ g' γ')

/-- Thread `b`'s assertion at stage `k` (0: before the lock, 1: holding
    it, 2: incremented, 3: released): its contribution, whether it holds
    the lock, and the invariant. -/
def At (x₀ : Int) (b : Bool) (holds : Bool) (dv : Int) : GAssn Gh := fun g σ =>
  g.d b = dv ∧ (g.holder = some b ↔ holds = true) ∧ Inv x₀ g σ.glob

theorem at_stable {x₀ : Int} {b holds : Bool} {dv : Int} :
    Stable (Gu x₀ (!b)) (At x₀ b holds dv) := by
  rintro g σ g' γ' ⟨hd, hh, hI⟩ ⟨hd', hheld, hnot, hinv⟩
  simp only [Bool.not_not] at hd' hheld hnot
  refine ⟨by rw [hd', hd], ?_, hinv hI⟩
  by_cases hb : g.holder = some b
  · rw [← hh, (hheld hb).1]; simp [hb]
  · have := hnot hb
    rw [← hh]; simp [hb, this]

theorem thread_rg (x₀ : Int) (b : Bool) :
    Triple prog.table RGTable.empty (Gu x₀ (!b)) (Gu x₀ b) (At x₀ b false 0) thread
      (At x₀ b false 1) (fun _ => At x₀ b false 1) := by
  refine Triple.seq (M := At x₀ b true 0) ?_ (Triple.seq (M := At x₀ b true 1) ?_ ?_)
  · -- LOCK m: become the holder
    refine Triple.await at_stable (by simp [Cmd.mayRet]) fun g σ ⟨hd, hh, hm, hx⟩ => ?_
    refine ⟨decide (σ.gv "m" = 0), by simp [evalBExpr, evalExpr, IntCmpOp.apply], fun hv => ?_⟩
    have hm0 : σ.gv "m" = 0 := by simpa using hv
    have hnone : g.holder = none := hm.1 hm0
    refine AtomicPost.gassign rfl (g' := { g with holder := some b }) (.of_gu ?_) ?_
    · refine ⟨by cases b <;> rfl, by simp [hnone], by simp, ?_⟩
      rintro -
      simp [Inv, State.updGVar, upd, GlobalState.gv]
      exact hx
    · refine ⟨by cases b <;> exact hd, by simp, ?_, ?_⟩
      · simp [State.updGVar, upd, GlobalState.gv]
      · simpa [State.updGVar, upd, GlobalState.gv] using hx
  · -- x := x + 1, my contribution with it
    refine Triple.gassign at_stable fun g σ ⟨hd, hh, hm, hx⟩ => ?_
    have hb : g.holder = some b := by simpa using hh
    refine ⟨σ.gv "x" + 1, rfl, g.setD b 1, .of_gu ?_, ?_⟩
    · refine ⟨by simp, fun h => ?_, fun _ => by simp [hb], fun _ => ?_⟩
      · rw [hb] at h; cases b <;> simp at h
      · refine ⟨by simpa [State.updGVar, upd, GlobalState.gv] using hm, ?_⟩
        simp only [State.updGVar, upd, GlobalState.gv, State.gv] at hx hd ⊢
        cases b <;> simp [Gh.setD, Gh.d] at hd ⊢ <;> omega
    · refine ⟨by simp, by simpa using hh, ?_, ?_⟩
      · simpa [State.updGVar, upd, GlobalState.gv] using hm
      · simp only [State.updGVar, upd, GlobalState.gv, State.gv] at hx hd ⊢
        cases b <;> simp [Gh.setD, Gh.d] at hd ⊢ <;> omega
  · -- UNLOCK m: nobody holds it
    refine Triple.gassign at_stable fun g σ ⟨hd, hh, hm, hx⟩ => ?_
    have hb : g.holder = some b := by simpa using hh
    refine ⟨0, rfl, { g with holder := none }, .of_gu ?_, ?_⟩
    · refine ⟨by cases b <;> rfl, fun h => ?_, fun _ => by simp, fun _ => ?_⟩
      · rw [hb] at h; cases b <;> simp at h
      · exact ⟨by simp [State.updGVar, upd, GlobalState.gv],
          by simpa [State.updGVar, upd, GlobalState.gv] using hx⟩
    · refine ⟨by cases b <;> exact hd, by simp, ?_, ?_⟩
      · simp [State.updGVar, upd, GlobalState.gv]
      · simpa [State.updGVar, upd, GlobalState.gv] using hx

/-- The start: nobody holds the lock, no contribution. -/
def Start (x₀ : Int) : GAssn Gh := fun g σ =>
  g.holder = none ∧ g.d₀ = 0 ∧ g.d₁ = 0 ∧ Inv x₀ g σ.glob

theorem main_rg (σ₀ : State) :
    Triple prog.table RGTable.empty ⊥ ⊤ (Start (σ₀.gv "x")) prog.main
      (fun _ => spec.post σ₀) (fun _ _ => spec.post σ₀) := by
  refine Triple.par_bool (T := fun _ => thread) (Rs := fun b => Gu (σ₀.gv "x") (!b))
    (Gs := Gu (σ₀.gv "x")) (Ps := fun b => At (σ₀.gv "x") b false 0)
    (Qs := fun b => At (σ₀.gv "x") b false 1) (thread_rg _) (fun _ => at_stable)
    (fun _ => Act.bot_le _) (fun _ => Act.le_refl _) (fun _ => Act.le_top _) Stable.bot ?_ ?_
  · rintro g σ ⟨hh, h0, h1, hI⟩ b
    cases b <;> exact ⟨by simpa [Gh.d] using ‹_›, by simp [hh], hI⟩
  · rintro g σ ℓ ⟨hd₀, -, -, hx⟩ ⟨hd₁, -, -, -⟩
    simp only [Gh.d] at hd₀ hd₁
    rg_simp [spec] at hx ⊢
    omega

theorem correct : CHolds spec prog := by
  refine Triple.cholds Valid.empty (fun σ₀ => Start (σ₀.gv "x")) ?_ (fun σ₀ _ _ => main_rg σ₀)
  intro σ₀ _ hm
  refine ⟨⟨none, 0, 0⟩, rfl, rfl, rfl, ?_, ?_⟩
  · rg_simp [spec] at hm ⊢; exact hm
  · rg_simp

end Locked

end LHL.Conc.RG.Tests
