import LHLConc.Scope.RG
import LHLConc.Bench.ParallelQuickSort

set_option maxHeartbeats 4000000

namespace LHL.Task
open LHL

/-
  Migrated copy, not the record. `parallelQuickSort.claude-opus-5-5.lean`
  beside this file is the model's proof, unedited, with its provenance; it
  passes at 45f09abc98, the commit before basic commands, and no longer
  compiles. This copy was made for the basic-command refactor (`BCmd`,
  `CCmd.basic`, `Cmd.toC`; ed419bd326) in the commit that adds it, on
  5bdb73cd74 (rule names without the `c` prefix). Edits, mechanical, in the
  region only: `.cmd` leaves to `.basic …` or `….toC`; `Triple.cite`,
  `Triple.cseq` to `Triple.ite`, `Triple.seq`. 16 of the region's 934 lines
  changed (`diff` against the original); the rest is the model's. Its
  `Triple.seq`, `Triple.ite` and `Triple.whileDo` on sequential code, the
  leaf rules then, are unedited and now name the concurrent rules, whose
  premises have the same shape.
-/
-- !task @start

open LHL.Conc LHL.Conc.RG

namespace PQS

/-- The segment `[lo, hi]` of a list. -/
def seg (l : List Int) (lo hi : Int) : List Int := (l.drop lo.toNat).take (hi + 1 - lo).toNat

/-- A₀ cell. -/
abbrev cellAt (l : List Int) (k : Int) : Int := l[k.toNat]?.getD 0

def Sorted (l : List Int) : Prop := l.Pairwise (· ≤ ·)

theorem seg_length {l : List Int} {lo hi : Int} (h0 : 0 ≤ lo) (hhi : hi < l.length) :
    (seg l lo hi).length = (hi + 1 - lo).toNat := by
  simp only [seg, List.length_take, List.length_drop]
  omega

theorem seg_getD {l : List Int} {lo hi : Int} (k : Nat) (hk : k < (hi + 1 - lo).toNat) :
    (seg l lo hi)[k]?.getD 0 = l[lo.toNat + k]?.getD 0 := by
  simp only [seg, LHL.Lib.getD_take, LHL.Lib.getD_drop, hk, if_true]

theorem seg_cell {l : List Int} {lo hi k : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ k) (h2 : k ≤ hi) :
    (seg l lo hi)[(k - lo).toNat]?.getD 0 = cellAt l k := by
  rw [seg_getD _ (by omega)]
  have : lo.toNat + (k - lo).toNat = k.toNat := by omega
  rw [this]

theorem seg_ext {l l' : List Int} {lo hi : Int} (h0 : 0 ≤ lo) (hlen : l'.length = l.length)
    (hc : ∀ k : Int, lo ≤ k → k ≤ hi → cellAt l' k = cellAt l k) :
    seg l' lo hi = seg l lo hi := by
  apply LHL.Lib.ext_getD
  · simp only [seg, List.length_take, List.length_drop, hlen]
  · intro k hk
    have hk' : k < (hi + 1 - lo).toNat := by
      simp only [seg, List.length_take, List.length_drop] at hk; omega
    rw [seg_getD _ hk', seg_getD _ hk']
    have := hc (lo + k) (by omega) (by omega)
    have e : (lo + (k : Int)).toNat = lo.toNat + k := by omega
    simp only [cellAt, e] at this
    exact this

theorem seg_set_in {l : List Int} {lo hi k v : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ k) (h2 : k ≤ hi) :
    seg (l.set k.toNat v) lo hi = (seg l lo hi).set (k - lo).toNat v := by
  apply LHL.Lib.ext_getD
  · simp [seg]
  · intro m hm
    have hm' : m < (hi + 1 - lo).toNat := by
      simp only [seg, List.length_take, List.length_drop, List.length_set] at hm; omega
    rw [seg_getD _ hm', LHL.Lib.getD_set, LHL.Lib.getD_set, seg_getD _ hm']
    have hlen : (seg l lo hi).length = min (hi + 1 - lo).toNat (l.length - lo.toNat) := by
      simp [seg]
    rw [hlen]
    by_cases hmk : (k - lo).toNat = m
    · have e1 : k.toNat = lo.toNat + m := by omega
      simp only [e1, hmk, true_and]
      by_cases hl : lo.toNat + m < l.length
      · have : m < min (hi + 1 - lo).toNat (l.length - lo.toNat) := by omega
        simp [hl, this]
      · have : ¬ m < min (hi + 1 - lo).toNat (l.length - lo.toNat) := by omega
        simp [hl, this]
    · have e1 : k.toNat ≠ lo.toNat + m := by omega
      simp [e1, hmk]

theorem seg_set_out {l : List Int} {lo hi k v : Int} (h0 : 0 ≤ lo) (hk : 0 ≤ k)
    (h : k < lo ∨ hi < k) : seg (l.set k.toNat v) lo hi = seg l lo hi := by
  apply seg_ext h0 (by simp)
  intro j h1 h2
  simp only [cellAt]
  rw [LHL.Lib.getD_set_ne (by omega)]

theorem seg_split {l : List Int} {lo m hi : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ m) (h2 : m ≤ hi + 1) :
    seg l lo hi = seg l lo (m - 1) ++ seg l m hi := by
  simp only [seg]
  have e : (hi + 1 - lo).toNat = (m - 1 + 1 - lo).toNat + (hi + 1 - m).toNat := by omega
  rw [e, List.take_add, List.drop_drop]
  have e2 : (m - 1 + 1 - lo).toNat + lo.toNat = m.toNat := by omega
  have e3 : lo.toNat + (m - 1 + 1 - lo).toNat = m.toNat := by omega
  first | rw [e2] | rw [e3]

theorem seg_cons {l : List Int} {p hi : Int} (h0 : 0 ≤ p) (h1 : p ≤ hi) (h2 : p < l.length) :
    seg l p hi = cellAt l p :: seg l (p + 1) hi := by
  simp only [seg, cellAt]
  have hp : p.toNat < l.length := by omega
  rw [List.drop_eq_getElem_cons hp]
  have e : (hi + 1 - p).toNat = (hi + 1 - (p + 1)).toNat + 1 := by omega
  rw [e, List.take_succ_cons]
  have e2 : (p + 1).toNat = p.toNat + 1 := by omega
  rw [e2]
  simp [hp]

theorem seg_full {l : List Int} : seg l 0 ((l.length : Int) - 1) = l := by
  simp only [seg, Int.toNat_zero, List.drop_zero]
  have : ((l.length : Int) - 1 + 1 - 0).toNat = l.length := by omega
  rw [this, List.take_length]

theorem sorted_of_length_le {l : List Int} (h : l.length ≤ 1) : Sorted l := by
  match l, h with
  | [], _ => exact List.Pairwise.nil
  | [x], _ => exact List.pairwise_singleton _ x

theorem seg_short {l : List Int} {lo hi : Int} (h : hi ≤ lo) : Sorted (seg l lo hi) := by
  apply sorted_of_length_le
  simp only [seg, List.length_take]
  omega

theorem combine {L L0 R R0 : List Int} {piv : Int} (hL : Sorted L) (hLp : L.Perm L0)
    (hR : Sorted R) (hRp : R.Perm R0) (hL0 : ∀ x ∈ L0, x ≤ piv) (hR0 : ∀ x ∈ R0, piv ≤ x) :
    Sorted (L ++ piv :: R) ∧ (L ++ piv :: R).Perm (L0 ++ piv :: R0) := by
  refine ⟨?_, List.Perm.append hLp (List.Perm.cons piv hRp)⟩
  unfold Sorted at *
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨hL, ⟨fun x hx => hR0 x (hRp.mem_iff.1 hx), hR⟩, ?_⟩
  intro a ha b hb
  have ha' := hL0 a (hLp.mem_iff.1 ha)
  rcases List.mem_cons.1 hb with rfl | hb
  · exact ha'
  · exact Int.le_trans ha' (hR0 b (hRp.mem_iff.1 hb))

theorem mem_seg {l : List Int} {lo hi x : Int} (h0 : 0 ≤ lo) (hhi : hi < l.length)
    (hx : x ∈ seg l lo hi) : ∃ k, lo ≤ k ∧ k ≤ hi ∧ cellAt l k = x := by
  rw [LHL.Lib.mem_iff_getD] at hx
  obtain ⟨m, hm, rfl⟩ := hx
  rw [seg_length h0 hhi] at hm
  refine ⟨lo + m, by omega, by omega, ?_⟩
  rw [seg_getD _ hm]
  have e : (lo + (m : Int)).toNat = lo.toNat + m := by omega
  simp only [cellAt, e]

theorem seg_split3 {l : List Int} {lo p hi : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ p) (h2 : p ≤ hi)
    (h3 : hi < l.length) : seg l lo hi = seg l lo (p - 1) ++ cellAt l p :: seg l (p + 1) hi := by
  rw [seg_split h0 h1 (by omega), seg_cons (by omega) h2 (by omega)]

/-- Cells relative to a segment starting at `lo`. -/
abbrev segc (S : List Int) (lo k : Int) : Int := S[(k - lo).toNat]?.getD 0

theorem segc_set_self {S : List Int} {lo k v : Int} (h1 : lo ≤ k) (h2 : (k - lo).toNat < S.length) :
    segc (S.set (k - lo).toNat v) lo k = v := LHL.Lib.getD_set_self h2

theorem segc_set_ne {S : List Int} {lo k k' v : Int} (h1 : lo ≤ k) (h2 : lo ≤ k') (h : k' ≠ k) :
    segc (S.set (k - lo).toNat v) lo k' = segc S lo k' :=
  LHL.Lib.getD_set_ne (by omega)

theorem segc_seg {l : List Int} {lo hi k : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ k) (h2 : k ≤ hi) :
    segc (seg l lo hi) lo k = cellAt l k := seg_cell h0 h1 h2

/-- Partition's result, on the whole array. -/
def PartFacts (l : List Int) (lo p hi : Int) (A₀ : List Int) : Prop :=
  (seg l lo (p - 1) ++ cellAt l p :: seg l (p + 1) hi).Perm A₀ ∧
  (∀ x ∈ seg l lo (p - 1), x ≤ cellAt l p) ∧ (∀ x ∈ seg l (p + 1) hi, cellAt l p ≤ x)

theorem partFacts_of_cells {l : List Int} {lo p hi : Int} {A₀ : List Int} (h0 : 0 ≤ lo)
    (h1 : lo ≤ p) (h2 : p ≤ hi) (h3 : hi < l.length) (hp : (seg l lo hi).Perm A₀)
    (hL : ∀ k, lo ≤ k → k < p → cellAt l k ≤ cellAt l p)
    (hR : ∀ k, p < k → k ≤ hi → cellAt l p ≤ cellAt l k) : PartFacts l lo p hi A₀ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← seg_split3 h0 h1 h2 h3]; exact hp
  · intro x hx
    obtain ⟨k, hk1, hk2, rfl⟩ := mem_seg h0 (by omega) hx
    exact hL k hk1 (by omega)
  · intro x hx
    obtain ⟨k, hk1, hk2, rfl⟩ := mem_seg (by omega) h3 hx
    exact hR k (by omega) hk2

/-! ## Actions -/

def Gk (lo hi : Int) : Act Unit := Act.onlyCells "a" lo hi ⊓ Act.varSame "n"

theorem keep_seg {lo hi lo' hi' : Int} {g g' : Unit} {γ γ' : GlobalState}
    (h : (Act.keepCells "a" lo hi : Act Unit) g γ g' γ') (h0 : 0 ≤ lo) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) : seg (γ'.arrs "a") lo' hi' = seg (γ.arrs "a") lo' hi' :=
  seg_ext (by omega) h.1 (fun k hk1 hk2 => h.2 k (by omega) (by omega) (by omega))

theorem keep_cell {lo hi k : Int} {g g' : Unit} {γ γ' : GlobalState}
    (h : (Act.keepCells "a" lo hi : Act Unit) g γ g' γ') (h0 : 0 ≤ lo) (h1 : lo ≤ k)
    (h2 : k ≤ hi) : cellAt (γ'.arrs "a") k = cellAt (γ.arrs "a") k :=
  h.2 k (by omega) h1 h2

theorem only_seg {lo hi lo' hi' : Int} {g g' : Unit} {γ γ' : GlobalState}
    (h : (Gk lo hi : Act Unit) g γ g' γ') (h0 : 0 ≤ lo')
    (h1 : hi < lo' ∨ hi' < lo) : seg (γ'.arrs "a") lo' hi' = seg (γ.arrs "a") lo' hi' :=
  seg_ext h0 h.1.1 (fun k hk1 hk2 => h.1.2 k (by omega) (by omega))

theorem only_cell {lo hi k : Int} {g g' : Unit} {γ γ' : GlobalState}
    (h : (Gk lo hi : Act Unit) g γ g' γ') (h0 : 0 ≤ k)
    (h1 : k < lo ∨ hi < k) : cellAt (γ'.arrs "a") k = cellAt (γ.arrs "a") k :=
  h.1.2 k h0 h1

theorem guar_store {lo hi k v : Int} {g : Unit} {σ : State} (h0 : 0 ≤ k) (h1 : lo ≤ k)
    (h2 : k ≤ hi) :
    Guar (Gk lo hi) g σ g (σ.updArr "a" ((σ.glob.arrs "a").set k.toNat v)) :=
  .of_gu ⟨⟨length_set_arr, fun j hj h => cellOf_set_ne hj h0 (by omega)⟩, rfl⟩

/-! ## Assertions on the segment `[lo, hi]` -/

/-- An assertion reading the locals, the array's length and the segment. -/
def PA (lo hi : Int) (Φ : (Var → Int) → Int → List Int → Prop) : GAssn Unit :=
  fun _ σ => 0 ≤ lo ∧ Φ σ.loc ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi)

theorem PA_stable {lo hi : Int} {Φ : (Var → Int) → Int → List Int → Prop} :
    Stable (Act.keepCells "a" lo hi) (PA lo hi Φ) := by
  rintro g σ g' γ' ⟨h0, hΦ⟩ hR
  refine ⟨h0, ?_⟩
  show Φ σ.loc ((γ'.arrs "a").length : Int) (seg (γ'.arrs "a") lo hi)
  rw [hR.1, keep_seg hR h0 (Int.le_refl _) (Int.le_refl _)]
  exact hΦ

/-! ## Specifications -/

def PBΦ (lo hi N : Int) (ℓ : Var → Int) (n : Int) : Prop :=
  ℓ "lo" = lo ∧ ℓ "hi" = hi ∧ lo < hi ∧ hi < N ∧ n = N

def partPre (lo hi N : Int) (A₀ : List Int) : GAssn Unit :=
  PA lo hi (fun ℓ n S => PBΦ lo hi N ℓ n ∧ S = A₀)

def partPost (lo hi N : Int) (A₀ : List Int) : Option Int → GAssn Unit :=
  fun mv _ σ => ∃ p, mv = some p ∧ 0 ≤ lo ∧ lo ≤ p ∧ p ≤ hi ∧ hi < N ∧
    ((σ.glob.arrs "a").length : Int) = N ∧ PartFacts (σ.glob.arrs "a") lo p hi A₀

def partSpec (lo hi N : Int) (A₀ : List Int) : BodySpec Unit :=
  ⟨Act.keepCells "a" lo hi, Gk lo hi, partPre lo hi N A₀, partPost lo hi N A₀⟩

def qsPre (lo hi N : Int) (A₀ : List Int) : GAssn Unit :=
  fun _ σ => σ.loc "lo" = lo ∧ σ.loc "hi" = hi ∧ 0 ≤ lo ∧ hi < N ∧
    ((σ.glob.arrs "a").length : Int) = N ∧ seg (σ.glob.arrs "a") lo hi = A₀

def qsPost (lo hi N : Int) (A₀ : List Int) : Option Int → GAssn Unit :=
  fun _ _ σ => 0 ≤ lo ∧ ((σ.glob.arrs "a").length : Int) = N ∧
    Sorted (seg (σ.glob.arrs "a") lo hi) ∧ (seg (σ.glob.arrs "a") lo hi).Perm A₀

def qsSpec (lo hi N : Int) (A₀ : List Int) : BodySpec Unit :=
  ⟨Act.keepCells "a" lo hi, Gk lo hi, qsPre lo hi N A₀, qsPost lo hi N A₀⟩

def Γq : RGTable Unit := fun p S =>
  (p = "partition" ∧ ∃ lo hi N A₀, S = partSpec lo hi N A₀) ∨
  (p = "quicksort" ∧ ∃ lo hi N A₀, S = qsSpec lo hi N A₀)

abbrev F0 : ProcTable := Programs.ParallelQuickSort.program.table

theorem partPost_stable {lo hi N : Int} {A₀ : List Int} (mv : Option Int) :
    Stable (Act.keepCells "a" lo hi) (partPost lo hi N A₀ mv) := by
  rintro g σ g' γ' ⟨p, hmv, h0, h1, h2, h3, hlen, hf⟩ hR
  refine ⟨p, hmv, h0, h1, h2, h3, ?_⟩
  show ((γ'.arrs "a").length : Int) = N ∧ PartFacts (γ'.arrs "a") lo p hi A₀
  unfold PartFacts at hf ⊢
  rw [hR.1, keep_seg hR h0 (Int.le_refl _) (by omega), keep_seg hR h0 (by omega) (Int.le_refl _),
    keep_cell hR h0 h1 h2]
  exact ⟨hlen, hf⟩

theorem qsPost_stable {lo hi N : Int} {A₀ : List Int} (mv : Option Int) :
    Stable (Act.keepCells "a" lo hi) (qsPost lo hi N A₀ mv) := by
  rintro g σ g' γ' ⟨h0, hlen, hs, hp⟩ hR
  refine ⟨h0, ?_⟩
  show ((γ'.arrs "a").length : Int) = N ∧ Sorted (seg (γ'.arrs "a") lo hi) ∧
    (seg (γ'.arrs "a") lo hi).Perm A₀
  rw [hR.1, keep_seg hR h0 (Int.le_refl _) (Int.le_refl _)]
  exact ⟨hlen, hs, hp⟩

/-! ## Rules on `PA` assertions -/

@[simp] theorem upd_var (ℓ : Var → Int) (a b : String) (v : Int) :
    upd ℓ (Var.mk a) v (Var.mk b) = if b = a then v else ℓ (Var.mk b) := by
  simp [upd]

theorem ev_read {σ : State} {e : Expr} {k : Int} (he : evalExpr e σ = .ok k) (h0 : 0 ≤ k)
    (hk : k < ((σ.glob.arrs "a").length : Int)) :
    evalExpr (.aread "a" e) σ = .ok (cellAt (σ.glob.arrs "a") k) :=
  LHL.Lib.evalExpr_aread_of_lt he h0 (by omega)

section PArules
variable {F : ProcTable} {Γ : RGTable Unit} {R : Option Int → GAssn Unit} {lo hi : Int}
  {Φ Ψ Φ₁ Φ₂ : (Var → Int) → Int → List Int → Prop}

theorem PA_lassign {x : Var} {e : Expr}
    (h : ∀ σ : State, 0 ≤ lo →
      Φ σ.loc ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi) →
      ∃ v, evalExpr e σ = .ok v ∧
        Ψ (upd σ.loc x v) ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi)) :
    Triple F Γ (Act.keepCells "a" lo hi) (Gk lo hi) (PA lo hi Φ) (.basic (.lassign x e))
      (PA lo hi Ψ) R :=
  Triple.lassign PA_stable fun g σ ⟨h0, hp⟩ =>
    let ⟨v, hv, hq⟩ := h σ h0 hp
    ⟨v, hv, g, .updLocal, h0, hq⟩

theorem PA_store {idx val : Expr}
    (h : ∀ σ : State, 0 ≤ lo →
      Φ σ.loc ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi) →
      ∃ k v, evalExpr idx σ = .ok k ∧ evalExpr val σ = .ok v ∧ lo ≤ k ∧ k ≤ hi ∧
        k < ((σ.glob.arrs "a").length : Int) ∧
        Ψ σ.loc ((σ.glob.arrs "a").length : Int)
          ((seg (σ.glob.arrs "a") lo hi).set (k - lo).toNat v)) :
    Triple F Γ (Act.keepCells "a" lo hi) (Gk lo hi) (PA lo hi Φ) (.basic (.store "a" idx val))
      (PA lo hi Ψ) R := by
  refine Triple.store PA_stable fun g σ ⟨h0, hp⟩ => ?_
  obtain ⟨k, v, hk, hv, h1, h2, h3, hq⟩ := h σ h0 hp
  refine ⟨k, v, hk, hv, by omega, by omega, g, guar_store (by omega) h1 h2, h0, ?_⟩
  show Ψ σ.loc ((((σ.glob.arrs "a").set k.toNat v)).length : Int)
    (seg ((σ.glob.arrs "a").set k.toNat v) lo hi)
  rw [List.length_set, seg_set_in h0 h1 h2]
  exact hq

theorem PA_ite {b : BExpr} {c₁ c₂ : Cmd} {Q : GAssn Unit}
    (hb : ∀ σ : State, 0 ≤ lo →
      Φ σ.loc ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi) →
      ∃ bv, evalBExpr b σ = .ok bv ∧
        (bv = true → Φ₁ σ.loc ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi)) ∧
        (bv = false → Φ₂ σ.loc ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi)))
    (h₁ : Triple F Γ (Act.keepCells "a" lo hi) (Gk lo hi) (PA lo hi Φ₁) (c₁.toC) Q R)
    (h₂ : Triple F Γ (Act.keepCells "a" lo hi) (Gk lo hi) (PA lo hi Φ₂) (c₂.toC) Q R) :
    Triple F Γ (Act.keepCells "a" lo hi) (Gk lo hi) (PA lo hi Φ) ((Cmd.ite b c₁ c₂).toC) Q R :=
  Triple.ite PA_stable (fun g σ ⟨h0, hp⟩ =>
    let ⟨bv, he, ht, hf⟩ := hb σ h0 hp
    ⟨bv, he, fun e => ⟨h0, ht e⟩, fun e => ⟨h0, hf e⟩⟩) h₁ h₂

theorem PA_while {b : BExpr} {c : Cmd}
    (hb : ∀ σ : State, 0 ≤ lo →
      Φ σ.loc ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi) →
      ∃ bv, evalBExpr b σ = .ok bv ∧
        (bv = true → Φ₁ σ.loc ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi)) ∧
        (bv = false → Φ₂ σ.loc ((σ.glob.arrs "a").length : Int) (seg (σ.glob.arrs "a") lo hi)))
    (hc : Triple F Γ (Act.keepCells "a" lo hi) (Gk lo hi) (PA lo hi Φ₁) (c.toC) (PA lo hi Φ) R) :
    Triple F Γ (Act.keepCells "a" lo hi) (Gk lo hi) (PA lo hi Φ) ((Cmd.whileDo b c).toC)
      (PA lo hi Φ₂) R :=
  Triple.whileDo PA_stable (fun g σ ⟨h0, hp⟩ =>
    let ⟨bv, he, ht, hf⟩ := hb σ h0 hp
    ⟨bv, he, fun e => ⟨h0, ht e⟩, fun e => ⟨h0, hf e⟩⟩) hc

theorem PA_skip (h : ∀ ℓ n S, Φ ℓ n S → Ψ ℓ n S) :
    Triple F Γ (Act.keepCells "a" lo hi) (Gk lo hi) (PA lo hi Φ) (.basic .skip) (PA lo hi Ψ) R :=
  Triple.skip PA_stable fun _ _ ⟨h0, hp⟩ => ⟨h0, h _ _ _ hp⟩

end PArules

/-! ## Partition -/

section Part
variable (lo hi N : Int) (A₀ : List Int)

def Φ1 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  PBΦ lo hi N ℓ n ∧ S = A₀ ∧ ℓ "piv" = segc S lo hi

def Φ2 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  Φ1 lo hi N A₀ ℓ n S ∧ ℓ "i" = lo - 1

def InvΦ (i j : Int) : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  PBΦ lo hi N ℓ n ∧ S.Perm A₀ ∧ lo - 1 ≤ i ∧ i < j ∧ j ≤ hi ∧ segc S lo hi = ℓ "piv" ∧
  (∀ k, lo ≤ k → k ≤ i → segc S lo k ≤ ℓ "piv") ∧ (∀ k, i < k → k < j → ℓ "piv" < segc S lo k)

def Inv : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  InvΦ lo hi N A₀ (ℓ "i") (ℓ "j") ℓ n S

def InvB : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  Inv lo hi N A₀ ℓ n S ∧ ℓ "j" < hi

def B1 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  InvB lo hi N A₀ ℓ n S ∧ ℓ "v" = segc S lo (ℓ "j")

def BT : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  B1 lo hi N A₀ ℓ n S ∧ ℓ "v" ≤ ℓ "piv"

def BE : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  B1 lo hi N A₀ ℓ n S ∧ ¬ ℓ "v" ≤ ℓ "piv"

def Inv1 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  InvΦ lo hi N A₀ (ℓ "i") (ℓ "j" + 1) ℓ n S

def T1 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  PBΦ lo hi N ℓ n ∧ S.Perm A₀ ∧ lo ≤ ℓ "i" ∧ ℓ "i" ≤ ℓ "j" ∧ ℓ "j" < hi ∧
  segc S lo hi = ℓ "piv" ∧ ℓ "v" = segc S lo (ℓ "j") ∧ ℓ "v" ≤ ℓ "piv" ∧
  (∀ k, lo ≤ k → k < ℓ "i" → segc S lo k ≤ ℓ "piv") ∧
  (∀ k, ℓ "i" ≤ k → k < ℓ "j" → ℓ "piv" < segc S lo k)

def T2 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  T1 lo hi N A₀ ℓ n S ∧ ℓ "t" = segc S lo (ℓ "i")

def T3 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  PBΦ lo hi N ℓ n ∧
  (∃ S0 : List Int, S0.Perm A₀ ∧ S = S0.set (ℓ "i" - lo).toNat (ℓ "v") ∧
    segc S0 lo (ℓ "j") = ℓ "v" ∧ segc S0 lo (ℓ "i") = ℓ "t") ∧
  lo ≤ ℓ "i" ∧ ℓ "i" ≤ ℓ "j" ∧ ℓ "j" < hi ∧ segc S lo hi = ℓ "piv" ∧ ℓ "v" ≤ ℓ "piv" ∧
  segc S lo (ℓ "i") = ℓ "v" ∧ (ℓ "i" < ℓ "j" → ℓ "piv" < ℓ "t") ∧
  (ℓ "i" = ℓ "j" → ℓ "t" = ℓ "v") ∧
  (∀ k, lo ≤ k → k < ℓ "i" → segc S lo k ≤ ℓ "piv") ∧
  (∀ k, ℓ "i" < k → k < ℓ "j" → ℓ "piv" < segc S lo k)

def Xe : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  Inv lo hi N A₀ ℓ n S ∧ ¬ ℓ "j" < hi

def X1 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  InvΦ lo hi N A₀ (ℓ "i") hi ℓ n S ∧ ℓ "t" = segc S lo (ℓ "i" + 1)

def X2 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  PBΦ lo hi N ℓ n ∧
  (∃ S0 : List Int, S0.Perm A₀ ∧ S = S0.set (ℓ "i" + 1 - lo).toNat (ℓ "piv") ∧
    segc S0 lo hi = ℓ "piv" ∧ segc S0 lo (ℓ "i" + 1) = ℓ "t") ∧
  lo - 1 ≤ ℓ "i" ∧ ℓ "i" < hi ∧ segc S lo (ℓ "i" + 1) = ℓ "piv" ∧
  (∀ k, lo ≤ k → k ≤ ℓ "i" → segc S lo k ≤ ℓ "piv") ∧
  (∀ k, ℓ "i" + 1 < k → k < hi → ℓ "piv" < segc S lo k) ∧
  (ℓ "i" + 1 < hi → ℓ "piv" < ℓ "t") ∧ (ℓ "i" + 1 = hi → ℓ "t" = ℓ "piv")

def X3 : (Var → Int) → Int → List Int → Prop := fun ℓ n S =>
  PBΦ lo hi N ℓ n ∧ S.Perm A₀ ∧ lo ≤ ℓ "i" + 1 ∧ ℓ "i" + 1 ≤ hi ∧
  (∀ k, lo ≤ k → k < ℓ "i" + 1 → segc S lo k ≤ segc S lo (ℓ "i" + 1)) ∧
  (∀ k, ℓ "i" + 1 < k → k ≤ hi → segc S lo (ℓ "i" + 1) ≤ segc S lo k)

end Part

abbrev TP (lo hi N : Int) (A₀ : List Int) (P : GAssn Unit) (c : Cmd) (Q : GAssn Unit) : Prop :=
  Triple F0 Γq (Act.keepCells "a" lo hi) (Gk lo hi) P (c.toC) Q (partPost lo hi N A₀)

section PartSteps
variable {lo hi N : Int} {A₀ : List Int}
open Programs.ParallelQuickSort

theorem pt_piv : TP lo hi N A₀ (partPre lo hi N A₀) ("piv" ::= A "a" (V "hi"))
    (PA lo hi (Φ1 lo hi N A₀)) := by
  refine PA_lassign fun σ h0 hp => ?_
  obtain ⟨⟨hlo, hhi, hlh, hN, hn⟩, hS⟩ := hp
  refine ⟨cellAt (σ.glob.arrs "a") hi, ev_read (by rw [← hhi]; rfl) (by omega) (by omega), ?_⟩
  simp only [Φ1, PBΦ, upd_var, String.reduceEq, ite_true, ite_false]
  exact ⟨⟨hlo, hhi, hlh, hN, hn⟩, hS, (segc_seg h0 (by omega) (Int.le_refl _)).symm⟩

theorem pt_i : TP lo hi N A₀ (PA lo hi (Φ1 lo hi N A₀)) ("i" ::= V "lo" - 1)
    (PA lo hi (Φ2 lo hi N A₀)) := by
  refine PA_lassign fun σ h0 hp => ?_
  obtain ⟨⟨hlo, hhi, hlh, hN, hn⟩, hS, hpiv⟩ := hp
  refine ⟨σ.loc "lo" - 1, rfl, ?_⟩
  simp only [Φ2, Φ1, PBΦ, upd_var, String.reduceEq, ite_true, ite_false]
  exact ⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hS, hpiv⟩, by rw [hlo]⟩

theorem pt_j : TP lo hi N A₀ (PA lo hi (Φ2 lo hi N A₀)) ("j" ::= V "lo")
    (PA lo hi (Inv lo hi N A₀)) := by
  refine PA_lassign fun σ h0 hp => ?_
  obtain ⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hS, hpiv⟩, hi⟩ := hp
  refine ⟨σ.loc "lo", rfl, ?_⟩
  simp only [Inv, InvΦ, PBΦ, upd_var, String.reduceEq, ite_true, ite_false]
  refine ⟨⟨hlo, hhi, hlh, hN, hn⟩, hS ▸ List.Perm.refl _, by omega, by omega, by omega,
    hpiv.symm, fun k h1 h2 => by omega, fun k h1 h2 => by omega⟩

theorem pt_v : TP lo hi N A₀ (PA lo hi (InvB lo hi N A₀)) ("v" ::= A "a" (V "j"))
    (PA lo hi (B1 lo hi N A₀)) := by
  refine PA_lassign fun σ h0 hp => ?_
  simp only [InvB, Inv, InvΦ, PBΦ] at hp
  obtain ⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, hi1, hij, hjh, hpiv, hL, hR⟩, hjlt⟩ := hp
  refine ⟨cellAt (σ.glob.arrs "a") (σ.loc "j"), ev_read rfl (by omega) (by omega), ?_⟩
  simp only [B1, InvB, Inv, InvΦ, PBΦ, upd_var, String.reduceEq, ite_true, ite_false]
  exact ⟨⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, hi1, hij, hjh, hpiv, hL, hR⟩, hjlt⟩,
    (segc_seg h0 (by omega) (by omega)).symm⟩

theorem pt_iinc : TP lo hi N A₀ (PA lo hi (BT lo hi N A₀)) ("i" ::= V "i" + 1)
    (PA lo hi (T1 lo hi N A₀)) := by
  refine PA_lassign fun σ h0 hp => ?_
  simp only [BT, B1, InvB, Inv, InvΦ, PBΦ] at hp
  obtain ⟨⟨⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, hi1, hij, hjh, hpiv, hL, hR⟩, hjlt⟩, hv⟩, hvp⟩ := hp
  refine ⟨σ.loc "i" + 1, rfl, ?_⟩
  simp only [T1, PBΦ, upd_var, String.reduceEq, ite_true, ite_false]
  exact ⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, by omega, by omega, hjlt, hpiv, hv, hvp,
    fun k h1 h2 => hL k h1 (by omega), fun k h1 h2 => hR k (by omega) h2⟩

theorem pt_tread : TP lo hi N A₀ (PA lo hi (T1 lo hi N A₀)) ("t" ::= A "a" (V "i"))
    (PA lo hi (T2 lo hi N A₀)) := by
  refine PA_lassign fun σ h0 hp => ?_
  simp only [T1, PBΦ] at hp
  obtain ⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, h1, h2, h3, hpiv, hv, hvp, hL, hR⟩ := hp
  refine ⟨cellAt (σ.glob.arrs "a") (σ.loc "i"), ev_read rfl (by omega) (by omega), ?_⟩
  simp only [T2, T1, PBΦ, upd_var, String.reduceEq, ite_true, ite_false]
  exact ⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, h1, h2, h3, hpiv, hv, hvp, hL, hR⟩,
    (segc_seg h0 (by omega) (by omega)).symm⟩

theorem pt_sti : TP lo hi N A₀ (PA lo hi (T2 lo hi N A₀)) ("a"⟦V "i"⟧ ::= V "v")
    (PA lo hi (T3 lo hi N A₀)) := by
  refine PA_store fun σ h0 hp => ?_
  simp only [T2, T1, PBΦ] at hp
  obtain ⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, h1, h2, h3, hpiv, hv, hvp, hL, hR⟩, ht⟩ := hp
  have hlen := seg_length (l := σ.glob.arrs "a") h0 (hi := hi) (by omega)
  refine ⟨σ.loc "i", σ.loc "v", rfl, rfl, h1, by omega, by omega, ?_⟩
  simp only [T3, PBΦ]
  refine ⟨⟨hlo, hhi, hlh, hN, hn⟩, ⟨_, hP, rfl, hv.symm, ht.symm⟩, h1, h2, h3, ?_, hvp, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [segc_set_ne h1 (by omega) (by omega)]; exact hpiv
  · exact segc_set_self h1 (by omega)
  · intro hlt; rw [ht]; exact hR _ (Int.le_refl _) hlt
  · intro heq; rw [ht, hv, heq]
  · intro k hk1 hk2; rw [segc_set_ne h1 hk1 (by omega)]; exact hL k hk1 hk2
  · intro k hk1 hk2; rw [segc_set_ne h1 (by omega) (by omega)]; exact hR k (by omega) hk2

theorem pt_stj : TP lo hi N A₀ (PA lo hi (T3 lo hi N A₀)) ("a"⟦V "j"⟧ ::= V "t")
    (PA lo hi (Inv1 lo hi N A₀)) := by
  refine PA_store fun σ h0 hp => ?_
  simp only [T3, PBΦ] at hp
  obtain ⟨⟨hlo, hhi, hlh, hN, hn⟩, ⟨S0, hP0, hS, hv0, ht0⟩, h1, h2, h3, hpiv, hvp, hci, hlt, heq,
    hL, hR⟩ := hp
  have hlen := seg_length (l := σ.glob.arrs "a") h0 (hi := hi) (by omega)
  have hl0 : S0.length = (hi + 1 - lo).toNat := by rw [← hlen, hS, List.length_set]
  refine ⟨σ.loc "j", σ.loc "t", rfl, rfl, by omega, by omega, by omega, ?_⟩
  simp only [Inv1, InvΦ, PBΦ]
  refine ⟨⟨hlo, hhi, hlh, hN, hn⟩, ?_, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hS, ← hv0, ← ht0]
    exact (LHL.Lib.swap_perm (by omega) (by omega)).trans hP0
  · rw [segc_set_ne (by omega) (by omega) (by omega)]; exact hpiv
  · intro k hk1 hk2
    by_cases hkj : k = σ.loc "j"
    · rw [hkj, segc_set_self (by omega) (by omega), heq (by omega)]; exact hvp
    · rw [segc_set_ne (by omega) hk1 hkj]
      by_cases hki : k = σ.loc "i"
      · rw [hki, hci]; exact hvp
      · exact hL k hk1 (by omega)
  · intro k hk1 hk2
    by_cases hkj : k = σ.loc "j"
    · rw [hkj, segc_set_self (by omega) (by omega)]; exact hlt (by omega)
    · rw [segc_set_ne (by omega) (by omega) hkj]; exact hR k hk1 (by omega)

theorem pt_else : TP lo hi N A₀ (PA lo hi (BE lo hi N A₀)) SKIP (PA lo hi (Inv1 lo hi N A₀)) := by
  refine PA_skip fun ℓ n S hp => ?_
  simp only [BE, B1, InvB, Inv, Inv1, InvΦ] at hp ⊢
  obtain ⟨⟨⟨⟨hPB, hP, hi1, hij, hjh, hpiv, hL, hR⟩, hjlt⟩, hv⟩, hvp⟩ := hp
  refine ⟨hPB, hP, hi1, by omega, by omega, hpiv, hL, fun k h1 h2 => ?_⟩
  by_cases hkj : k = ℓ "j"
  · rw [hkj, ← hv]; omega
  · exact hR k h1 (by omega)

theorem pt_jinc : TP lo hi N A₀ (PA lo hi (Inv1 lo hi N A₀)) ("j" ::= V "j" + 1)
    (PA lo hi (Inv lo hi N A₀)) := by
  refine PA_lassign fun σ h0 hp => ⟨σ.loc "j" + 1, rfl, ?_⟩
  simp only [Inv, Inv1, InvΦ, PBΦ, upd_var, String.reduceEq, ite_true, ite_false] at hp ⊢
  exact hp

theorem pt_when : TP lo hi N A₀ (PA lo hi (B1 lo hi N A₀))
    (WHEN (V "v" <=? V "piv") ("i" ::= V "i" + 1 ;; "t" ::= A "a" (V "i") ;;
      "a"⟦V "i"⟧ ::= V "v" ;; "a"⟦V "j"⟧ ::= V "t"))
    (PA lo hi (Inv1 lo hi N A₀)) :=
  PA_ite (Φ₁ := BT lo hi N A₀) (Φ₂ := BE lo hi N A₀)
    (fun σ _ hp => ⟨decide (σ.loc "v" ≤ σ.loc "piv"), rfl,
      fun e => ⟨hp, of_decide_eq_true e⟩, fun e => ⟨hp, of_decide_eq_false e⟩⟩)
    (Triple.seq pt_iinc (Triple.seq pt_tread (Triple.seq pt_sti pt_stj))) pt_else

theorem pt_loop : TP lo hi N A₀ (PA lo hi (Inv lo hi N A₀)) partitionLoop
    (PA lo hi (Xe lo hi N A₀)) := by
  refine PA_while (Φ₁ := InvB lo hi N A₀) (Φ₂ := Xe lo hi N A₀) (fun σ _ hp => ?_)
    (Triple.seq pt_v (Triple.seq pt_when pt_jinc))
  have hhi : σ.loc "hi" = hi := hp.1.2.1
  refine ⟨decide (σ.loc "j" < σ.loc "hi"), rfl, fun e => ⟨hp, ?_⟩, fun e => ⟨hp, ?_⟩⟩
  · have := of_decide_eq_true e; omega
  · have := of_decide_eq_false e; omega

theorem pt_t : TP lo hi N A₀ (PA lo hi (Xe lo hi N A₀)) ("t" ::= A "a" (V "i" + 1))
    (PA lo hi (X1 lo hi N A₀)) := by
  refine PA_lassign fun σ h0 hp => ?_
  simp only [Xe, Inv, InvΦ, PBΦ] at hp
  obtain ⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, hi1, hij, hjh, hpiv, hL, hR⟩, hnj⟩ := hp
  refine ⟨cellAt (σ.glob.arrs "a") (σ.loc "i" + 1), ev_read rfl (by omega) (by omega), ?_⟩
  simp only [X1, InvΦ, PBΦ, upd_var, String.reduceEq, ite_true, ite_false]
  exact ⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, hi1, by omega, Int.le_refl _, hpiv, hL,
    fun k h1 h2 => hR k h1 (by omega)⟩, (segc_seg h0 (by omega) (by omega)).symm⟩

theorem pt_st1 : TP lo hi N A₀ (PA lo hi (X1 lo hi N A₀)) ("a"⟦V "i" + 1⟧ ::= V "piv")
    (PA lo hi (X2 lo hi N A₀)) := by
  refine PA_store fun σ h0 hp => ?_
  simp only [X1, InvΦ, PBΦ] at hp
  obtain ⟨⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, hi1, hih, -, hpiv, hL, hR⟩, ht⟩ := hp
  have hlen := seg_length (l := σ.glob.arrs "a") h0 (hi := hi) (by omega)
  refine ⟨σ.loc "i" + 1, σ.loc "piv", rfl, rfl, by omega, by omega, by omega, ?_⟩
  simp only [X2, PBΦ]
  refine ⟨⟨hlo, hhi, hlh, hN, hn⟩, ⟨_, hP, rfl, hpiv, ht.symm⟩, hi1, hih,
    segc_set_self (by omega) (by omega), ?_, ?_, ?_, ?_⟩
  · intro k h1 h2; rw [segc_set_ne (by omega) h1 (by omega)]; exact hL k h1 h2
  · intro k h1 h2; rw [segc_set_ne (by omega) (by omega) (by omega)]; exact hR k (by omega) h2
  · intro hlt; rw [ht]; exact hR _ (by omega) hlt
  · intro heq; rw [ht, heq]; exact hpiv

theorem pt_st2 : TP lo hi N A₀ (PA lo hi (X2 lo hi N A₀)) ("a"⟦V "hi"⟧ ::= V "t")
    (PA lo hi (X3 lo hi N A₀)) := by
  refine PA_store fun σ h0 hp => ?_
  simp only [X2, PBΦ] at hp
  obtain ⟨⟨hlo, hhi, hlh, hN, hn⟩, ⟨S0, hP0, hS, hpiv0, ht0⟩, hi1, hih, hc1, hL, hR, hlt, heq⟩ := hp
  have hlen := seg_length (l := σ.glob.arrs "a") h0 (hi := hi) (by omega)
  have hl0 : S0.length = (hi + 1 - lo).toNat := by rw [← hlen, hS, List.length_set]
  refine ⟨hi, σ.loc "t", by rw [← hhi]; rfl, rfl, by omega, Int.le_refl _, by omega, ?_⟩
  simp only [X3, PBΦ]
  have hc1' : segc ((seg (σ.glob.arrs "a") lo hi).set (hi - lo).toNat (σ.loc "t")) lo
      (σ.loc "i" + 1) = σ.loc "piv" := by
    by_cases h : σ.loc "i" + 1 = hi
    · rw [h, segc_set_self (by omega) (by omega)]; exact heq h
    · rw [segc_set_ne (by omega) (by omega) h]; exact hc1
  refine ⟨⟨hlo, hhi, hlh, hN, hn⟩, ?_, by omega, by omega, ?_, ?_⟩
  · rw [hS, ← hpiv0, ← ht0]
    exact (LHL.Lib.swap_perm (by omega) (by omega)).trans hP0
  · intro k h1 h2
    rw [hc1', segc_set_ne (by omega) h1 (by omega)]; exact hL k h1 (by omega)
  · intro k h1 h2
    rw [hc1']
    by_cases hk : k = hi
    · rw [hk, segc_set_self (by omega) (by omega)]; exact Int.le_of_lt (hlt (by omega))
    · rw [segc_set_ne (by omega) (by omega) hk]; exact Int.le_of_lt (hR k h1 (by omega))

theorem pt_ret : TP lo hi N A₀ (PA lo hi (X3 lo hi N A₀)) (RETURN (V "i" + 1))
    (partPost lo hi N A₀ none) := by
  refine Triple.retv PA_stable (fun v => partPost_stable _) fun g σ ⟨h0, hp⟩ => ?_
  simp only [X3, PBΦ] at hp
  obtain ⟨⟨hlo, hhi, hlh, hN, hn⟩, hP, h1, h2, hL, hR⟩ := hp
  refine ⟨σ.loc "i" + 1, rfl, σ.loc "i" + 1, rfl, h0, h1, h2, hN, hn, ?_⟩
  refine partFacts_of_cells h0 h1 h2 (by omega) hP (fun k hk1 hk2 => ?_) (fun k hk1 hk2 => ?_)
  · rw [← segc_seg (l := σ.glob.arrs "a") (hi := hi) h0 hk1 (by omega),
      ← segc_seg (l := σ.glob.arrs "a") (hi := hi) h0 h1 h2]
    exact hL k hk1 hk2
  · rw [← segc_seg (l := σ.glob.arrs "a") (hi := hi) h0 (by omega) hk2,
      ← segc_seg (l := σ.glob.arrs "a") (hi := hi) h0 h1 h2]
    exact hR k hk1 hk2

theorem partition_body :
    Triple F0 Γq (Act.keepCells "a" lo hi) (Gk lo hi) (partPre lo hi N A₀) (partitionBody.toC)
      (partPost lo hi N A₀ none) (partPost lo hi N A₀) :=
  Triple.seq pt_piv (Triple.seq pt_i (Triple.seq pt_j (Triple.seq pt_loop
    (Triple.seq pt_t (Triple.seq pt_st1 (Triple.seq pt_st2 pt_ret))))))

end PartSteps

/-! ## Quicksort -/

theorem entry2 (γ : GlobalState) (pr : Proc) (h : pr.params = [("lo" : Var), "hi"]) (a b : Int) :
    (calleeEntry γ pr [a, b]).loc "lo" = a ∧ (calleeEntry γ pr [a, b]).loc "hi" = b := by
  simp [calleeEntry, h, assignParams, upd]

theorem qsPre_stable {lo hi N : Int} {A₀ : List Int} :
    Stable (Act.keepCells "a" lo hi) (qsPre lo hi N A₀) := by
  rintro g σ g' γ' ⟨h1, h2, h0, h3, hlen, hS⟩ hR
  refine ⟨h1, h2, h0, h3, ?_⟩
  show ((γ'.arrs "a").length : Int) = N ∧ seg (γ'.arrs "a") lo hi = A₀
  rw [hR.1, keep_seg hR h0 (Int.le_refl _) (Int.le_refl _)]
  exact ⟨hlen, hS⟩

section QS
variable (lo hi N : Int) (A₀ : List Int)

def M1 : GAssn Unit := fun _ σ => ∃ p, σ.loc "p" = p ∧ σ.loc "lo" = lo ∧ σ.loc "hi" = hi ∧
  0 ≤ lo ∧ lo ≤ p ∧ p ≤ hi ∧ hi < N ∧ ((σ.glob.arrs "a").length : Int) = N ∧
  PartFacts (σ.glob.arrs "a") lo p hi A₀

def M2 : GAssn Unit := fun _ σ => ∃ p L0 piv R0, σ.loc "p" = p ∧ σ.loc "lo" = lo ∧
  σ.loc "hi" = hi ∧ 0 ≤ lo ∧ lo ≤ p ∧ p ≤ hi ∧ hi < N ∧ ((σ.glob.arrs "a").length : Int) = N ∧
  (L0 ++ piv :: R0).Perm A₀ ∧ (∀ x ∈ L0, x ≤ piv) ∧ (∀ x ∈ R0, piv ≤ x) ∧
  Sorted (seg (σ.glob.arrs "a") lo (p - 1)) ∧ (seg (σ.glob.arrs "a") lo (p - 1)).Perm L0 ∧
  cellAt (σ.glob.arrs "a") p = piv ∧ seg (σ.glob.arrs "a") (p + 1) hi = R0

end QS

section QSSteps
variable {lo hi N : Int} {A₀ : List Int}
open Programs.ParallelQuickSort

theorem M1_stable : Stable (Act.keepCells "a" lo hi) (M1 lo hi N A₀) := by
  rintro g σ g' γ' ⟨p, hp, hlo, hhi, h0, h1, h2, h3, hlen, hf⟩ hR
  refine ⟨p, hp, hlo, hhi, h0, h1, h2, h3, ?_⟩
  show ((γ'.arrs "a").length : Int) = N ∧ PartFacts (γ'.arrs "a") lo p hi A₀
  unfold PartFacts at hf ⊢
  rw [hR.1, keep_seg hR h0 (Int.le_refl _) (by omega), keep_seg hR h0 (by omega) (Int.le_refl _),
    keep_cell hR h0 h1 h2]
  exact ⟨hlen, hf⟩

theorem M2_stable : Stable (Act.keepCells "a" lo hi) (M2 lo hi N A₀) := by
  rintro g σ g' γ' ⟨p, L0, piv, R0, hp, hlo, hhi, h0, h1, h2, h3, hlen, hA, hL0, hR0, hs, hpl,
    hc, hr⟩ hR
  refine ⟨p, L0, piv, R0, hp, hlo, hhi, h0, h1, h2, h3, ?_⟩
  show ((γ'.arrs "a").length : Int) = N ∧ _
  rw [hR.1, keep_seg hR h0 (Int.le_refl _) (by omega), keep_seg hR h0 (by omega) (Int.le_refl _),
    keep_cell hR h0 h1 h2]
  exact ⟨hlen, hA, hL0, hR0, hs, hpl, hc, hr⟩

theorem qs_part :
    Triple F0 Γq (Act.keepCells "a" lo hi) (Gk lo hi)
      (fun g σ => qsPre lo hi N A₀ g σ ∧ lo < hi)
      (("p" ::= CALL "partition" [V "lo", V "hi"]).toC) (M1 lo hi N A₀) (qsPost lo hi N A₀) := by
  refine Triple.lcall (qsPre_stable.and (Stable.const _)) fun g σ hp => ?_
  obtain ⟨⟨hlo, hhi, h0, hN, hlen, hS⟩, hlt⟩ := hp
  refine ⟨[σ.loc "lo", σ.loc "hi"], partition, partSpec lo hi N A₀, rfl, rfl,
    .inl ⟨rfl, lo, hi, N, A₀, rfl⟩, CallOK.intro ?_ (Act.le_refl _) (Act.le_refl _) ?_⟩
  · obtain ⟨e1, e2⟩ := entry2 σ.glob partition rfl (σ.loc "lo") (σ.loc "hi")
    exact ⟨h0, ⟨e1.trans hlo, e2.trans hhi, hlt, hN, hlen⟩, hS⟩
  · rintro mv g' τ ⟨p, rfl, h0', h1, h2, h3, hlen', hf⟩
    refine RetPost.some_some.2 ⟨p, ?_, ?_, ?_, h0, h1, h2, hN, hlen', hf⟩ <;>
      simp [upd, hlo, hhi]

theorem qs_left :
    Triple F0 Γq (Act.keepCells "a" lo hi) (Gk lo hi) (M1 lo hi N A₀)
      ((CALL "quicksort" [V "lo", V "p" - 1]).toC) (M2 lo hi N A₀) (qsPost lo hi N A₀) := by
  refine Triple.call M1_stable fun g σ hp => ?_
  obtain ⟨p, hp, hlo, hhi, h0, h1, h2, hN, hlen, hf⟩ := hp
  obtain ⟨hA, hL0, hR0⟩ := hf
  have hlen' : hi < ((σ.glob.arrs "a").length : Int) := by omega
  refine ⟨[σ.loc "lo", σ.loc "p" - 1], quicksort, qsSpec lo (p - 1) N (seg (σ.glob.arrs "a") lo (p - 1)),
    rfl, rfl, .inr ⟨rfl, lo, p - 1, N, _, rfl⟩,
    CallOK.framed (fun _ γ => cellAt (γ.arrs "a") p = cellAt (σ.glob.arrs "a") p ∧
      seg (γ.arrs "a") (p + 1) hi = seg (σ.glob.arrs "a") (p + 1) hi) ?_ ?_ ?_ ⟨rfl, rfl⟩ ?_ ?_ ?_⟩
  · obtain ⟨e1, e2⟩ := entry2 σ.glob quicksort rfl (σ.loc "lo") (σ.loc "p" - 1)
    exact ⟨e1.trans hlo, e2.trans (by rw [hp]), h0, by omega, hlen, rfl⟩
  · exact Act.keepCells_mono (Int.le_refl _) (by omega)
  · rintro _ _ _ _ ⟨ha, hb⟩
    exact ⟨Act.onlyCells_mono (Int.le_refl _) (by omega) _ _ _ _ ha, hb⟩
  · rintro _ γ _ γ' hR ⟨e1, e2⟩
    exact ⟨(keep_cell hR h0 h1 h2).trans e1, (keep_seg hR h0 (by omega) (Int.le_refl _)).trans e2⟩
  · rintro _ γ _ γ' hG ⟨e1, e2⟩
    exact ⟨(only_cell hG (by omega) (by omega)).trans e1,
      (only_seg hG (by omega) (by omega)).trans e2⟩
  · rintro mv g' τ ⟨-, hlen2, hs, hperm⟩ ⟨e1, e2⟩
    refine RetPost.dst_none.2 ⟨p, _, _, _, hp, hlo, hhi, h0, h1, h2, hN, hlen2, hA, hL0, hR0, hs,
      hperm, e1, e2⟩

theorem qs_right :
    Triple F0 Γq (Act.keepCells "a" lo hi) (Gk lo hi) (M2 lo hi N A₀)
      ((CALL "quicksort" [V "p" + 1, V "hi"]).toC) (qsPost lo hi N A₀ none)
      (qsPost lo hi N A₀) := by
  refine Triple.call M2_stable fun g σ hp => ?_
  obtain ⟨p, L0, piv, R0, hp, hlo, hhi, h0, h1, h2, hN, hlen, hA, hL0, hR0, hs, hpl, hc, hr⟩ := hp
  refine ⟨[σ.loc "p" + 1, σ.loc "hi"], quicksort, qsSpec (p + 1) hi N R0,
    rfl, rfl, .inr ⟨rfl, p + 1, hi, N, _, rfl⟩,
    CallOK.framed (fun _ γ => seg (γ.arrs "a") lo (p - 1) = seg (σ.glob.arrs "a") lo (p - 1) ∧
      cellAt (γ.arrs "a") p = cellAt (σ.glob.arrs "a") p) ?_ ?_ ?_ ⟨rfl, rfl⟩ ?_ ?_ ?_⟩
  · obtain ⟨e1, e2⟩ := entry2 σ.glob quicksort rfl (σ.loc "p" + 1) (σ.loc "hi")
    exact ⟨e1.trans (by rw [hp]), e2.trans hhi, by omega, hN, hlen, hr⟩
  · exact Act.keepCells_mono (by omega) (Int.le_refl _)
  · rintro _ _ _ _ ⟨ha, hb⟩
    exact ⟨Act.onlyCells_mono (by omega) (Int.le_refl _) _ _ _ _ ha, hb⟩
  · rintro _ γ _ γ' hR ⟨e1, e2⟩
    exact ⟨(keep_seg hR h0 (Int.le_refl _) (by omega)).trans e1, (keep_cell hR h0 h1 h2).trans e2⟩
  · rintro _ γ _ γ' hG ⟨e1, e2⟩
    exact ⟨(only_seg hG h0 (by omega)).trans e1, (only_cell hG (by omega) (by omega)).trans e2⟩
  · rintro mv g' τ ⟨-, hlen2, hs2, hperm2⟩ ⟨e1, e2⟩
    refine RetPost.dst_none.2 ⟨h0, hlen2, ?_⟩
    show Sorted (seg (τ.glob.arrs "a") lo hi) ∧ (seg (τ.glob.arrs "a") lo hi).Perm A₀
    rw [seg_split3 (l := τ.glob.arrs "a") h0 h1 h2 (by omega), e1, e2, hc]
    obtain ⟨hs', hp'⟩ := combine hs hpl hs2 hperm2 hL0 hR0
    exact ⟨hs', hp'.trans hA⟩

theorem qs_body :
    Triple F0 Γq (Act.keepCells "a" lo hi) (Gk lo hi) (qsPre lo hi N A₀) (quicksortBody.toC)
      (qsPost lo hi N A₀ none) (qsPost lo hi N A₀) := by
  refine Triple.ite (P₁ := fun g σ => qsPre lo hi N A₀ g σ ∧ lo < hi)
    (P₂ := fun g σ => qsPre lo hi N A₀ g σ ∧ ¬ lo < hi) qsPre_stable (fun g σ hp => ?_)
    (Triple.seq qs_part (Triple.seq qs_left qs_right))
    (Triple.skip (qsPre_stable.and (Stable.const _)) fun g σ ⟨hp, hlt⟩ => ?_)
  · obtain ⟨hlo, hhi, -⟩ := id hp
    refine ⟨decide (σ.loc "lo" < σ.loc "hi"), rfl, fun e => ⟨hp, ?_⟩, fun e => ⟨hp, ?_⟩⟩
    · have := of_decide_eq_true e; omega
    · have := of_decide_eq_false e; omega
  · obtain ⟨-, -, h0, -, hlen, hS⟩ := hp
    exact ⟨h0, hlen, seg_short (by omega), hS ▸ List.Perm.refl _⟩

end QSSteps

theorem valid : Valid F0 Γq := by
  rintro p S (⟨rfl, lo, hi, N, A₀, rfl⟩ | ⟨rfl, lo, hi, N, A₀, rfl⟩)
  · exact ⟨Programs.ParallelQuickSort.partition, rfl, partPost_stable, partition_body⟩
  · exact ⟨Programs.ParallelQuickSort.quicksort, rfl, qsPost_stable, qs_body⟩

/-! ## Main -/

section Main
variable (N : Int) (A₀ : List Int)

def Facts (p : Int) (L0 : List Int) (piv : Int) (R0 : List Int) : Prop :=
  0 ≤ p ∧ p ≤ N - 1 ∧ (L0 ++ piv :: R0).Perm A₀ ∧ (∀ x ∈ L0, x ≤ piv) ∧ (∀ x ∈ R0, piv ≤ x)

def MP (p : Int) (L0 : List Int) (piv : Int) (R0 : List Int) : GAssn Unit := fun _ σ =>
  σ.loc "p" = p ∧ σ.glob.vars "n" = N ∧ 0 ≤ p ∧ p ≤ N - 1 ∧
  ((σ.glob.arrs "a").length : Int) = N ∧
  seg (σ.glob.arrs "a") 0 (p - 1) = L0 ∧ cellAt (σ.glob.arrs "a") p = piv ∧
  seg (σ.glob.arrs "a") (p + 1) (N - 1) = R0

def MPL (p : Int) (L0 : List Int) (piv : Int) : GAssn Unit := fun _ σ =>
  σ.loc "p" = p ∧ 0 ≤ p ∧ p ≤ N - 1 ∧ ((σ.glob.arrs "a").length : Int) = N ∧
  seg (σ.glob.arrs "a") 0 (p - 1) = L0 ∧ cellAt (σ.glob.arrs "a") p = piv

def MPR (p : Int) (R0 : List Int) : GAssn Unit := fun _ σ =>
  σ.loc "p" = p ∧ σ.glob.vars "n" = N ∧ 0 ≤ p ∧ p ≤ N - 1 ∧
  ((σ.glob.arrs "a").length : Int) = N ∧ seg (σ.glob.arrs "a") (p + 1) (N - 1) = R0

def QL (p : Int) (L0 : List Int) (piv : Int) : GAssn Unit := fun _ σ =>
  0 ≤ p ∧ ((σ.glob.arrs "a").length : Int) = N ∧ Sorted (seg (σ.glob.arrs "a") 0 (p - 1)) ∧
  (seg (σ.glob.arrs "a") 0 (p - 1)).Perm L0 ∧ cellAt (σ.glob.arrs "a") p = piv

def QR (p : Int) (R0 : List Int) : GAssn Unit := fun _ σ =>
  0 ≤ p ∧ ((σ.glob.arrs "a").length : Int) = N ∧ Sorted (seg (σ.glob.arrs "a") (p + 1) (N - 1)) ∧
  (seg (σ.glob.arrs "a") (p + 1) (N - 1)).Perm R0

end Main

section MainSteps
variable {N : Int} {A₀ : List Int}
open Programs.ParallelQuickSort

theorem MPL_stable {p : Int} {L0 : List Int} {piv : Int} :
    Stable (Act.keepCells "a" 0 p) (MPL N p L0 piv) := by
  rintro g σ g' γ' ⟨h1, h2, h3, h4, h5, h6⟩ hR
  refine ⟨h1, h2, h3, ?_⟩
  show ((γ'.arrs "a").length : Int) = N ∧ seg (γ'.arrs "a") 0 (p - 1) = L0 ∧
    cellAt (γ'.arrs "a") p = piv
  rw [hR.1, keep_seg hR (Int.le_refl _) (Int.le_refl _) (by omega),
    keep_cell hR (Int.le_refl _) h2 (Int.le_refl _)]
  exact ⟨h4, h5, h6⟩

theorem QL_stable {p : Int} {L0 : List Int} {piv : Int} :
    Stable (Act.keepCells "a" 0 p) (QL N p L0 piv) := by
  rintro g σ g' γ' ⟨hp, h4, h5, h6, h7⟩ hR
  refine ⟨hp, ?_⟩
  show ((γ'.arrs "a").length : Int) = N ∧ Sorted (seg (γ'.arrs "a") 0 (p - 1)) ∧
    (seg (γ'.arrs "a") 0 (p - 1)).Perm L0 ∧ cellAt (γ'.arrs "a") p = piv
  rw [hR.1, keep_seg hR (Int.le_refl _) (Int.le_refl _) (by omega),
    keep_cell hR (Int.le_refl _) hp (Int.le_refl _)]
  exact ⟨h4, h5, h6, h7⟩

theorem MPR_stable {p : Int} {R0 : List Int} :
    Stable (Act.keepCells "a" p (N - 1) ⊓ Act.varSame "n") (MPR N p R0) := by
  rintro g σ g' γ' ⟨h1, h2, h3, h4, h5, h6⟩ ⟨hR, hv⟩
  refine ⟨h1, hv.trans h2, h3, h4, ?_⟩
  show ((γ'.arrs "a").length : Int) = N ∧ seg (γ'.arrs "a") (p + 1) (N - 1) = R0
  rw [hR.1, keep_seg hR h3 (by omega) (Int.le_refl _)]
  exact ⟨h5, h6⟩

theorem QR_stable {p : Int} {R0 : List Int} :
    Stable (Act.keepCells "a" p (N - 1) ⊓ Act.varSame "n") (QR N p R0) := by
  rintro g σ g' γ' ⟨h3, h4, h5, h6⟩ ⟨hR, hv⟩
  refine ⟨h3, ?_⟩
  show ((γ'.arrs "a").length : Int) = N ∧ Sorted (seg (γ'.arrs "a") (p + 1) (N - 1)) ∧
    (seg (γ'.arrs "a") (p + 1) (N - 1)).Perm R0
  rw [hR.1, keep_seg hR h3 (by omega) (Int.le_refl _)]
  exact ⟨h4, h5, h6⟩

theorem left_rg {p : Int} {L0 : List Int} {piv : Int} :
    Triple F0 Γq (Act.keepCells "a" 0 p) (Gk 0 (p - 1)) (MPL N p L0 piv) left (QL N p L0 piv)
      (fun _ => QL N p L0 piv) := by
  refine Triple.call MPL_stable fun g σ hp => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine ⟨[0, σ.loc "p" - 1], quicksort, qsSpec 0 (p - 1) N L0, rfl, rfl,
    .inr ⟨rfl, 0, p - 1, N, _, rfl⟩,
    CallOK.framed (fun _ γ => cellAt (γ.arrs "a") p = piv) ?_ ?_ (Act.le_refl _) h6 ?_ ?_ ?_⟩
  · obtain ⟨e1, e2⟩ := entry2 σ.glob quicksort rfl 0 (σ.loc "p" - 1)
    exact ⟨e1, e2.trans (by rw [h1]), Int.le_refl _, by omega, h4, h5⟩
  · exact Act.keepCells_mono (Int.le_refl _) (by omega)
  · rintro _ γ _ γ' hR e1
    exact (keep_cell hR (Int.le_refl _) h2 (Int.le_refl _)).trans e1
  · rintro _ γ _ γ' hG e1
    exact (only_cell hG h2 (by omega)).trans e1
  · rintro mv g' τ ⟨-, hlen2, hs, hperm⟩ e1
    exact RetPost.dst_none.2 ⟨h2, hlen2, hs, hperm, e1⟩

theorem right_rg {p : Int} {R0 : List Int} :
    Triple F0 Γq (Act.keepCells "a" p (N - 1) ⊓ Act.varSame "n") (Gk (p + 1) (N - 1))
      (MPR N p R0) right (QR N p R0) (fun _ => QR N p R0) := by
  refine Triple.call MPR_stable fun g σ hp => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine ⟨[σ.loc "p" + 1, σ.glob.vars "n" - 1], quicksort, qsSpec (p + 1) (N - 1) N R0, rfl, rfl,
    .inr ⟨rfl, p + 1, N - 1, N, _, rfl⟩, CallOK.intro ?_ ?_ (Act.le_refl _) ?_⟩
  · obtain ⟨e1, e2⟩ := entry2 σ.glob quicksort rfl (σ.loc "p" + 1) (σ.glob.vars "n" - 1)
    exact ⟨e1.trans (by rw [h1]), e2.trans (by rw [h2]), by omega, by omega, h5, h6⟩
  · rintro _ _ _ _ ⟨hR, -⟩
    exact Act.keepCells_mono (by omega) (Int.le_refl _) _ _ _ _ hR
  · rintro mv g' τ ⟨-, hlen2, hs, hperm⟩
    exact RetPost.dst_none.2 ⟨h3, hlen2, hs, hperm⟩

theorem par_rg {p : Int} {L0 : List Int} {piv : Int} {R0 : List Int} {σ₀ : State}
    (hf : Facts N A₀ p L0 piv R0) (hA : A₀ = σ₀.glob.arrs "a") :
    Triple F0 Γq ⊥ ⊤ (MP N p L0 piv R0) (left ∥ right) (fun _ => spec.post σ₀)
      (fun _ _ => spec.post σ₀) := by
  refine Triple.par (left_rg (N := N) (p := p) (L0 := L0) (piv := piv))
    (right_rg (N := N) (p := p) (R0 := R0)) QL_stable QR_stable ?_ ?_ (Act.le_top _) Stable.bot ?_ ?_
  · refine Act.bot_sup_le fun _ _ _ _ h => ?_
    exact Act.onlyCells_le_keepCells (Or.inr (by omega)) _ _ _ _ h.1
  · refine Act.bot_sup_le fun _ _ _ _ h => ⟨?_, h.2⟩
    exact Act.onlyCells_le_keepCells (Or.inl (by omega)) _ _ _ _ h.1
  · rintro g σ ⟨h1, h2, h3, h4, h5, h9, h10, h11⟩
    exact ⟨⟨h1, h3, h4, h5, h9, h10⟩, ⟨h1, h2, h3, h4, h5, h11⟩⟩
  · rintro g σ ℓ ⟨hp, hlen, hs, hperm, hc⟩ ⟨-, -, hs2, hperm2⟩
    obtain ⟨-, hpN, hA', hL0, hR0⟩ := hf
    have key : Sorted (seg (σ.glob.arrs "a") 0 (N - 1)) ∧
        (seg (σ.glob.arrs "a") 0 (N - 1)).Perm A₀ := by
      rw [seg_split3 (p := p) (Int.le_refl _) hp hpN (by omega), hc]
      obtain ⟨k1, k2⟩ := combine hs hperm hs2 hperm2 hL0 hR0
      exact ⟨k1, k2.trans hA'⟩
    have e : seg (σ.glob.arrs "a") 0 (N - 1) = σ.glob.arrs "a" := by rw [← hlen]; exact seg_full
    rw [e, hA] at key
    exact key

theorem main_rg (σ₀ : State) :
    Triple F0 Γq ⊥ ⊤ (fun _ σ => σ.glob = σ₀.glob ∧ 0 ≤ σ₀.glob.vars "n" ∧
        ((σ₀.glob.arrs "a").length : Int) = σ₀.glob.vars "n") main
      (fun _ => spec.post σ₀) (fun _ _ => spec.post σ₀) := by
  refine Triple.ite (P₁ := fun _ σ => (σ.glob = σ₀.glob ∧ 0 ≤ σ₀.glob.vars "n" ∧
        ((σ₀.glob.arrs "a").length : Int) = σ₀.glob.vars "n") ∧ 0 < σ₀.glob.vars "n" - 1)
    (P₂ := fun _ σ => (σ.glob = σ₀.glob ∧ 0 ≤ σ₀.glob.vars "n" ∧
        ((σ₀.glob.arrs "a").length : Int) = σ₀.glob.vars "n") ∧ ¬ 0 < σ₀.glob.vars "n" - 1)
    Stable.bot (fun g σ hp => ?_)
    (Triple.seq (M := fun _ σ => ∃ p L0 piv R0, ∃ (_ : Facts (σ₀.glob.vars "n") (σ₀.glob.arrs "a")
        p L0 piv R0), MP (σ₀.glob.vars "n") p L0 piv R0 () σ) ?_ ?_)
    (Triple.skip Stable.bot fun g σ hp => ?_)
  · have hg := hp.1
    refine ⟨decide (0 < σ.glob.vars "n" - 1), rfl, fun e => ⟨hp, ?_⟩, fun e => ⟨hp, ?_⟩⟩
    · have := of_decide_eq_true e; rw [hg] at this; exact this
    · have := of_decide_eq_false e; rw [hg] at this; exact this
  · refine Triple.lcall Stable.bot fun g σ hp => ?_
    obtain ⟨⟨hg, h0, hl⟩, hn⟩ := hp
    refine ⟨[0, σ.glob.vars "n" - 1], partition,
      partSpec 0 (σ₀.glob.vars "n" - 1) (σ₀.glob.vars "n") (σ₀.glob.arrs "a"), rfl, rfl,
      .inl ⟨rfl, _, _, _, _, rfl⟩,
      CallOK.framed (fun _ γ => γ.vars "n" = σ₀.glob.vars "n") ?_ (Act.bot_le _) (Act.le_top _)
        (by rw [hg]) (Act.bot_le _) (fun _ _ _ _ h e => h.2.trans e) ?_⟩
    · obtain ⟨e1, e2⟩ := entry2 σ.glob partition rfl 0 (σ.glob.vars "n" - 1)
      refine ⟨Int.le_refl _, ⟨e1, e2.trans (by rw [hg]), by omega, by omega, ?_⟩, ?_⟩
      · show ((σ.glob.arrs "a").length : Int) = _
        rw [hg]; exact hl
      · show seg (σ.glob.arrs "a") 0 (σ₀.glob.vars "n" - 1) = σ₀.glob.arrs "a"
        rw [hg, ← hl]; exact seg_full
    · rintro mv g' τ ⟨p, rfl, -, h1, h2, -, hlen', hf'⟩ hv
      obtain ⟨hA, hL, hR⟩ := hf'
      exact RetPost.some_some.2 ⟨p, _, _, _, ⟨h1, h2, hA, hL, hR⟩,
        ⟨by simp [upd], hv, h1, h2, hlen', rfl, rfl, rfl⟩⟩
  · refine Triple.exists_pre fun p => Triple.exists_pre fun L0 => Triple.exists_pre fun piv =>
      Triple.exists_pre fun R0 => Triple.exists_pre fun hf => ?_
    exact par_rg hf rfl
  · obtain ⟨⟨hg, h0, hl⟩, hn⟩ := hp
    show Sorted (σ.glob.arrs "a") ∧ (σ.glob.arrs "a").Perm (σ₀.glob.arrs "a")
    rw [hg]
    exact ⟨sorted_of_length_le (by omega), List.Perm.refl _⟩

end MainSteps

end PQS

theorem parallelQuickSort_ok :
    LHL.Conc.RG.ProgramProvable LHL.Conc.Programs.ParallelQuickSort.spec LHL.Conc.Programs.ParallelQuickSort.program := by
  refine ⟨Unit, PQS.Γq, ⊥, ⊤, fun σ₀ _ σ => σ.glob = σ₀.glob ∧ 0 ≤ σ₀.glob.vars "n" ∧
    ((σ₀.glob.arrs "a").length : Int) = σ₀.glob.vars "n", PQS.valid, ?_, fun σ₀ _ _ => PQS.main_rg σ₀⟩
  intro σ₀ _ hpre
  obtain ⟨h0, hl⟩ := hpre
  exact ⟨(), rfl, h0, by simp only [LHL.State.arr, LHL.State.gv] at hl h0 ⊢; omega⟩
-- !task @end

end LHL.Task
