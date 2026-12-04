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
  A recursive procedure called by two threads, proved with the recursive
  call rule (`Triple.call` over a contract table, `RG/Call.lean`).

      proc fill(lo, hi) {
        if lo < hi then { a[lo] := 1; call fill(lo + 1, hi) } else skip
      }
      main: call fill(0, 5) ∥ call fill(5, 10)          -- a has 10 cells

  The contract of `fill` is a family, one specification per range
  `[lo, hi)`: under the rely "nobody else changes `a`'s length or a cell
  of `[lo, hi)`", guaranteeing "I change no length and no cell outside
  `[lo, hi)`", from `lo`, `hi` bound to the range's ends, the range ends
  filled with `1`.  The body's proof calls `fill` on `[lo + 1, hi)`,
  whose specification it reads from the table: the rely of `[lo, hi)`
  is within that of `[lo + 1, hi)`, its guarantee within that of
  `[lo, hi)`, and the cell just written is a frame fact both keep.
  The two threads' ranges are disjoint, so each guarantee is within the
  other's rely.
-/
import LHLConc.RG

namespace LHL.Conc.RG.TestRec

open LHL LHL.Conc LHL.Conc.RG

/-! ## The program -/

abbrev a : GAVar := ⟨"a"⟩
abbrev lo : Var := ⟨"lo"⟩
abbrev hi : Var := ⟨"hi"⟩
abbrev fillN : PName := ⟨"fill"⟩

def fillBody : Cmd :=
  .ite (.intCmp .lt (.lvar lo) (.lvar hi))
    (.seq (.store a (.lvar lo) (.lit 1))
      (.call fillN [.intBinop .add (.lvar lo) (.lit 1), .lvar hi]))
    .skip

def fill : Proc := { params := [lo, hi], locals := [], body := fillBody }

def prog : CProgram where
  ints := []
  arrays := [(a, .lit 10)]
  procs := [(fillN, fill)]
  locals := []
  main := .par (.basic (.call fillN [.lit 0, .lit 5])) (.basic (.call fillN [.lit 5, .lit 10]))

def spec : CSpec where
  pre := fun _ => True
  post := fun _ σ => ∀ k : Int, 0 ≤ k → k < 10 → cellOf σ.glob a k = 1

/-! ## Relations, contract, table

  The ranges are `[l, h)`, the library's `Act.keepCells`/`onlyCells`
  (`RG/Arrays.lean`) on the closed `[l, h - 1]`. -/

/-- No length of `a` changes, and no cell of `[l, h)`. -/
abbrev Keep (l h : Int) : Act Unit := Act.keepCells a l (h - 1)

/-- No length of `a` changes, and no cell outside `[l, h)`. -/
abbrev Allow (l h : Int) : Act Unit := Act.onlyCells a l (h - 1)

def Filled (l h : Int) (γ : GlobalState) : Prop :=
  ∀ k, 0 ≤ k → l ≤ k → k < h → cellOf γ a k = 1

/-- The specification of `fill` on `[l, h)`. -/
def fillSpec (l h : Int) : BodySpec Unit where
  rely := Keep l h
  guar := Allow l h
  pre := fun _ σ => σ.loc lo = l ∧ σ.loc hi = h ∧ 0 ≤ l ∧ h ≤ (σ.glob.arrs a).length
  post := fun _ _ σ => Filled l h σ.glob

/-- The table: `fill` with every range. -/
def Γ : RGTable Unit := fun p S => p = fillN ∧ ∃ l h, S = fillSpec l h

theorem filled_stable {l h : Int} : Stable (Keep l h) (fun _ σ => Filled l h σ.glob) := by
  intro _ σ _ γ' hf ⟨_, hc⟩ k h0 h1 h2
  rw [State.withGlob_glob, hc k h0 h1 (by omega)]; exact hf k h0 h1 h2

theorem pre_stable {l h : Int} : Stable (Keep l h) (fillSpec l h).pre := by
  rintro _ σ _ γ' ⟨h1, h2, h3, h4⟩ ⟨hlen, _⟩
  exact ⟨h1, h2, h3, by rw [State.withGlob_glob, hlen]; exact h4⟩

/-! ## The body, for every range, by the recursive call rule -/

theorem fill_rg (l h : Int) :
    Triple prog.table Γ (Keep l h) (Allow l h) (fillSpec l h).pre fillBody.toC
      ((fillSpec l h).post none) (fillSpec l h).post := by
  -- the assertions
  let P₁ : GAssn Unit := fun g σ => (fillSpec l h).pre g σ ∧ l < h
  let P₂ : GAssn Unit := fun g σ => (fillSpec l h).pre g σ ∧ ¬ l < h
  let M : GAssn Unit := fun g σ => P₁ g σ ∧ cellOf σ.glob a l = 1
  have hP₁ : Stable (Keep l h) P₁ := pre_stable.and (Stable.const _)
  have hP₂ : Stable (Keep l h) P₂ := pre_stable.and (Stable.const _)
  have hM : Stable (Keep l h) M := by
    refine hP₁.and_of fun g σ g' γ' hp hc ⟨_, hk⟩ => ?_
    obtain ⟨⟨_, _, h3, _⟩, hlt⟩ := hp
    rw [State.withGlob_glob, hk l h3 (Int.le_refl _) (by omega)]; exact hc
  refine Triple.ite (P₁ := P₁) (P₂ := P₂) pre_stable ?_ (Triple.seq (M := M) ?_ ?_) ?_
  · -- the test
    rintro g σ ⟨h1, h2, h3, h4⟩
    refine ⟨decide (l < h), by simp [evalBExpr, evalExpr, IntCmpOp.apply, h1, h2], ?_, ?_⟩
    · intro hv; exact ⟨⟨h1, h2, h3, h4⟩, by simpa using hv⟩
    · intro hv; exact ⟨⟨h1, h2, h3, h4⟩, by simpa using hv⟩
  · -- a[lo] := 1
    refine Triple.store hP₁ fun g σ ⟨⟨h1, h2, h3, h4⟩, hlt⟩ => ?_
    have hl : l.toNat < (σ.glob.arrs a).length := by omega
    refine ⟨l, 1, by simp [evalExpr, h1], rfl, h3, hl, g,
      Guar.store_onlyCells h3 (Int.le_refl _) (by omega), ?_⟩
    refine ⟨⟨⟨h1, h2, h3, ?_⟩, hlt⟩, cellOf_set_self hl⟩
    rw [State.updArr, length_set_arr]; exact h4
  · -- call fill(lo + 1, hi): the table's specification on [l + 1, h)
    refine Triple.call hM fun g σ ⟨⟨⟨h1, h2, h3, h4⟩, hlt⟩, hc⟩ => ?_
    refine ⟨[l + 1, h], fill, fillSpec (l + 1) h,
      by simp [evalArgs, evalExpr, IntBinOp.apply, h1, h2], rfl, ⟨rfl, _, _, rfl⟩, ?_⟩
    refine CallOK.framed (fun _ γ => cellOf γ a l = 1) ?_
      (Act.keepCells_mono (by omega) (Int.le_refl _)) (Act.onlyCells_mono (by omega) (Int.le_refl _))
      hc ?_ ?_ ?_
    · refine ⟨rfl, rfl, by omega, ?_⟩
      simp only [calleeEntry]; omega
    · intro _ _ _ _ ⟨_, hk⟩ hf
      rw [hk l h3 (Int.le_refl _) (by omega)]; exact hf
    · intro _ _ _ _ ⟨_, hk⟩ hf
      rw [hk l h3 (by omega)]; exact hf
    · intro mv g' τ hpost hf
      simp only [RetPost.dst_none]
      intro k hk0 hk1 hk2
      by_cases hkl : k = l
      · subst hkl; exact hf
      · exact hpost k hk0 (by omega) hk2
  · -- else: nothing to fill
    refine Triple.skip hP₂ fun g σ ⟨_, hlt⟩ k _ h1 h2 => ?_
    omega

theorem Γ_valid : Valid prog.table Γ := by
  rintro p S ⟨rfl, l, h, rfl⟩
  exact ⟨fill, rfl, fun _ => filled_stable, fill_rg l h⟩

/-! ## The two threads -/

def LenPre : GAssn Unit := fun _ σ => (σ.glob.arrs a).length = 10

theorem thread_rg (l h : Int) (hl : 0 ≤ l) (hh : h ≤ 10) :
    Triple prog.table Γ (Keep l h) (Allow l h) LenPre
      (.basic (.call fillN [.lit l, .lit h])) (fun _ σ => Filled l h σ.glob)
      (fun _ _ σ => Filled l h σ.glob) := by
  have hst : Stable (Keep l h) LenPre := fun _ σ _ γ' hp ⟨hlen, _⟩ => by
    simp only [LenPre] at hp ⊢; rw [hlen]; exact hp
  refine Triple.call hst fun g σ hp => ?_
  refine ⟨[l, h], fill, fillSpec l h, rfl, rfl, ⟨rfl, _, _, rfl⟩, ?_⟩
  refine CallOK.intro ⟨rfl, rfl, hl, ?_⟩ (Act.le_refl _) (Act.le_refl _) ?_
  · simp only [calleeEntry]; simp only [LenPre] at hp; omega
  · intro mv g' τ hpost
    simp only [RetPost.dst_none]; exact hpost

theorem main_rg (σ₀ : State) :
    Triple prog.table Γ ⊥ ⊤ LenPre prog.main (fun _ => spec.post σ₀) (fun _ _ => spec.post σ₀) := by
  refine Triple.par (thread_rg 0 5 (by omega) (by omega)) (thread_rg 5 10 (by omega) (by omega))
    filled_stable filled_stable ?_ ?_ (fun _ _ _ _ _ => trivial) (Stable.bot) (fun _ _ h => ⟨h, h⟩) ?_
  · exact Act.bot_sup_le (Act.onlyCells_le_keepCells (by omega))
  · exact Act.bot_sup_le (Act.onlyCells_le_keepCells (by omega))
  · intro _ σ _ h₁ h₂ k h0 hk
    by_cases h5 : k < 5
    · exact h₁ k h0 (by omega) h5
    · exact h₂ k h0 (by omega) hk

/-- **The program is correct**: every interleaving fills the ten cells. -/
theorem prog_correct : CHolds spec prog := by
  refine Triple.cholds Γ_valid (fun _ => LenPre) ?_ (fun σ₀ _ _ => main_rg σ₀)
  rintro σ₀ ⟨gv, contents, rfl, hlen⟩ -
  refine ⟨(), ?_⟩
  have := hlen a
  simpa [LenPre, prog, findSize, evalExpr] using this

end LHL.Conc.RG.TestRec
