import LHL.WP.WPHelpers
import LHL.Bench.Textbook.QuickSortIter

namespace LHL.Task
open LHL

-- !task @start

/-! ### The fall-through fragment of `WpD`

`Wp F c Q σ`: a `WpD` derivation (empty contract table) of `c` from `σ`
whose every exit falls through into `Q` (`LHL.WP.okOnly`).  One rewrite
lemma per command, each the method's `WpD.*_iff` read at this
postcondition (evaluations as a `match`), and the invariant rule
`WpD.whileInv` for loops. -/

/-- A derivation of `c` from `σ` that falls through into `Q`. -/
def Wp (F : ProcTable) (c : Cmd) (Q : State → Prop) (σ : State) : Prop :=
  LHL.WP.WpD F (specContracts F []) c (LHL.WP.okOnly Q) σ

theorem wp_skip {F Q σ} : Wp F .skip Q σ ↔ Q σ := LHL.WP.WpD.skip_iff

theorem wp_lassign {F x e Q σ} :
    Wp F (.lassign x e) Q σ ↔
      match evalExpr e σ with
      | .ok v => Q (σ.updLocal x v)
      | .error _ => False := by
  rw [Wp, LHL.WP.WpD.lassign_iff]; split <;> simp_all [LHL.WP.okOnly]

theorem wp_store {F ga idx val Q σ} :
    Wp F (.store ga idx val) Q σ ↔
      match evalExpr idx σ, evalExpr val σ with
      | .ok i, .ok v =>
          0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length ∧
            Q (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))
      | _, _ => False := by
  rw [Wp, LHL.WP.WpD.store_iff]; split <;> simp_all [LHL.WP.okOnly]

theorem wp_seq {F c₁ c₂ Q σ} : Wp F (.seq c₁ c₂) Q σ ↔ Wp F c₁ (Wp F c₂ Q) σ := by
  rw [Wp, LHL.WP.WpD.seq_iff, LHL.WP.onOk_okOnly]; rfl

theorem wp_ite {F b c₁ c₂ Q σ} :
    Wp F (.ite b c₁ c₂) Q σ ↔
      match evalBExpr b σ with
      | .ok true => Wp F c₁ Q σ
      | .ok false => Wp F c₂ Q σ
      | .error _ => False := by
  rw [Wp, LHL.WP.WpD.ite_iff]; split <;> simp_all [Wp]

/-- The loop rule: an invariant `I` that holds now, is preserved by the
    body when the guard is true, and gives `Q` when it is false. -/
theorem wp_while {F b c Q σ} (I : State → Prop) (h0 : I σ)
    (hstep : ∀ σ, I σ →
      match evalBExpr b σ with
      | .ok true => Wp F c I σ
      | .ok false => Q σ
      | .error _ => False) :
    Wp F (.whileDo b c) Q σ := by
  refine LHL.WP.WpD.whileInv I h0 fun τ hτ => ?_
  have h := hstep τ hτ
  split at h
  · exact ⟨true, ‹_›, fun _ => by rwa [LHL.WP.onOk_okOnly], fun h' => absurd h' (by decide)⟩
  · exact ⟨false, ‹_›, fun h' => absurd h' (by decide), fun _ => h⟩
  · exact h.elim

/-- From `main`'s body to the task statement. -/
theorem provable_of_wp {s : Spec} {prog : Program} {proc : Proc}
    (hmain : findProc prog.procs prog.main = some proc)
    (h : ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
      Wp prog.table proc.body (fun σ => s.post σ₀ (.ok σ)) σ₀) : LHL.WP.ProgramProvable s prog :=
  LHL.WP.programProvable_of_noSpecs ⟨proc, hmain, fun σ₀ hentry hpre =>
    LHL.WP.WpD.ok_conseq (h σ₀ hentry hpre) fun _ h => h⟩

attribute [local simp] evalExpr evalBExpr IntCmpOp.apply IntBinOp.apply IntUnOp.apply
  State.updLocal State.updArr upd

/-! ### List lemmas for iterative quicksort -/

theorem qs_take_set_succ {L : List Int} {o : Nat} {z : Int} (h : o < L.length) :
    (L.set o z).take (o + 1) = L.take o ++ [z] := by
  induction L generalizing o with
  | nil => simp at h
  | cons x t ih =>
    cases o with
    | zero => simp
    | succ o => simp at h; simp [ih (by omega)]

/-- The stack contents for a list of pending ranges, bottom first. -/
def qsFlat : List (Int × Int) → List Int
  | [] => []
  | r :: t => r.1 :: r.2 :: qsFlat t

theorem qsFlat_append (rs : List (Int × Int)) (r : Int × Int) :
    qsFlat (rs ++ [r]) = qsFlat rs ++ [r.1, r.2] := by
  induction rs with
  | nil => rfl
  | cons s t ih => simp [qsFlat, ih]

theorem qsFlat_length (rs : List (Int × Int)) : (qsFlat rs).length = 2 * rs.length := by
  induction rs with
  | nil => rfl
  | cons s t ih => simp [qsFlat, ih]; omega

theorem qs_take_pop {L X : List Int} {n : Nat} {l h : Int} (hn : n ≤ L.length)
    (ht : L.take n = X ++ [l, h]) :
    ∃ h1 : n - 2 < L.length, ∃ h2 : n - 1 < L.length,
      L[n - 2] = l ∧ L[n - 1] = h ∧ L.take (n - 2) = X := by
  have hlen : n = X.length + 2 := by
    have := congrArg List.length ht; simp at this; omega
  subst hlen
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · have := congrArg (fun L => L[X.length]?) ht
    simp [] at this
    simp [List.getElem?_eq_getElem (show X.length < L.length by omega)] at this
    simpa using this
  · have := congrArg (fun L => L[X.length + 1]?) ht
    simp [] at this
    simp [List.getElem?_eq_getElem (show X.length + 1 < L.length by omega)] at this
    simpa using this
  · have := congrArg (fun L => L.take X.length) ht
    simp [List.take_take] at this
    simpa using this

theorem qs_push {L X : List Int} {n : Nat} {l h : Int} (ht : L.take n = X) (hn : n + 1 < L.length) :
    ((L.set n l).set (n + 1) h).take (n + 2) = X ++ [l, h] := by
  rw [show n + 2 = (n + 1) + 1 by omega, qs_take_set_succ (by simp; omega),
    qs_take_set_succ (by omega), ht]
  simp

theorem qs_depth : ∀ (rs : List (Int × Int)) (L B : Int), L ≤ B →
    (∀ r ∈ rs, L ≤ r.1 ∧ r.1 ≤ r.2 + 1 ∧ r.2 + 2 ≤ B) →
    rs.Pairwise (fun r s => r.2 + 2 ≤ s.1) → (rs.length : Int) ≤ B - L
  | [], L, B, hLB, _, _ => by simp; omega
  | r :: t, L, B, _, hb, hp => by
    rw [List.pairwise_cons] at hp
    have hr := hb r (by simp)
    have ih := qs_depth t (r.1 + 1) B (by omega)
      (fun s hs => by have := hb s (by simp [hs]); have := hp.1 s hs; omega) hp.2
    simp; omega

/-- Two positions not inside one pending range are in order. -/
def QsS (a : List Int) (rs : List (Int × Int)) : Prop :=
  ∀ p q (hpq : p < q) (hq : q < a.length), (∀ r ∈ rs, ¬ (r.1 ≤ p ∧ (q : Int) ≤ r.2)) →
    a[p]'(by omega) ≤ a[q]

open LHL.Bench.Textbook.QuickSortIter in
theorem qsS_sorted {a : List Int} (h : QsS a []) : Sorted a := by
  unfold Sorted
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact h i j hij hj (by simp)

theorem qsS_init {a : List Int} : QsS a [(0, (a.length : Int) - 1)] := by
  intro p q hpq hq h
  exact ((h (0, (a.length : Int) - 1) (by simp)) ⟨by simp, by simp; omega⟩).elim

theorem qsS_pop {a : List Int} {rs : List (Int × Int)} {l h : Int} (hS : QsS a (rs ++ [(l, h)]))
    (hlh : h ≤ l) : QsS a rs := by
  intro p q hpq hq hn
  refine hS p q hpq hq fun r hr => ?_
  simp at hr
  rcases hr with hr | hr
  · exact hn r hr
  · subst hr; simp; omega

theorem qs_seg_mem {a a' : List Int} {lo hi q : Nat} (hlen : a'.length = a.length)
    (ht : a'.take lo = a.take lo) (hd : a'.drop (hi + 1) = a.drop (hi + 1)) (hp : a'.Perm a)
    (h1 : lo ≤ q) (h2 : q ≤ hi) (h3 : hi < a.length) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ ∃ hx : x < a.length, a'[q]'(by omega) = a[x] := by
  have split : ∀ L : List Int, L = L.take lo ++ ((L.take (hi + 1)).drop lo ++ L.drop (hi + 1)) := by
    intro L
    rw [← List.append_assoc]
    conv => lhs; rw [← List.take_append_drop (hi + 1) L]
    congr 1
    have : L.take lo = (L.take (hi + 1)).take lo := by rw [List.take_take]; congr 1; omega
    rw [this, List.take_append_drop]
  have hseg : ((a'.take (hi + 1)).drop lo).Perm ((a.take (hi + 1)).drop lo) := by
    have hp' := hp
    rw [split a', split a, ht, hd, List.perm_append_left_iff, List.perm_append_right_iff] at hp'
    exact hp'
  have hmem : a'[q]'(by omega) ∈ (a'.take (hi + 1)).drop lo := by
    rw [List.mem_iff_getElem]
    refine ⟨q - lo, by simp; omega, ?_⟩
    simp [List.getElem_drop, List.getElem_take]
    congr 1; omega
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp (hseg.mem_iff.mp hmem)
  simp at hk
  refine ⟨lo + k, by omega, by omega, by omega, ?_⟩
  rw [← hkv]
  simp [List.getElem_drop, List.getElem_take]

theorem qsS_step {a a' : List Int} {rs : List (Int × Int)} {lo hi pp : Nat}
    (hlen : a'.length = a.length) (h1 : lo ≤ pp) (h2 : pp ≤ hi) (h3 : hi < a.length)
    (hS : QsS a (rs ++ [((lo : Int), (hi : Int))])) (hrs : ∀ r ∈ rs, r.2 + 2 ≤ (lo : Int))
    (ht : a'.take lo = a.take lo) (hd : a'.drop (hi + 1) = a.drop (hi + 1)) (hp : a'.Perm a)
    (hleft : ∀ x (hx : x < pp), lo ≤ x → a'[x]'(by omega) ≤ a'[pp]'(by omega))
    (hright : ∀ y (hy : y ≤ hi), pp < y → a'[pp]'(by omega) ≤ a'[y]'(by omega)) :
    QsS a' (rs ++ [((lo : Int), (pp : Int) - 1), ((pp : Int) + 1, (hi : Int))]) := by
  intro p q hpq hq hn
  have hnrs : ∀ r ∈ rs, ¬ (r.1 ≤ p ∧ (q : Int) ≤ r.2) := fun r hr => hn r (by simp [hr])
  have hnL : ¬ ((lo : Int) ≤ p ∧ (q : Int) ≤ (pp : Int) - 1) := hn ((lo : Int), (pp : Int) - 1) (by simp)
  have hnR : ¬ ((pp : Int) + 1 ≤ p ∧ (q : Int) ≤ hi) := hn ((pp : Int) + 1, (hi : Int)) (by simp)
  have hT : ∀ i (hi1 : i < lo) (hi2 : i < a'.length), a'[i] = a[i]'(by omega) := by
    intro i hi1 hi2
    have := congrArg (fun L => L[i]?) ht
    simp [hi1] at this
    rw [List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  have hD : ∀ i (hi1 : hi < i) (hi2 : i < a'.length), a'[i] = a[i]'(by omega) := by
    intro i hi1 hi2
    have := congrArg (fun L => L[i - (hi + 1)]?) hd
    simp [List.getElem?_drop] at this
    rw [show hi + 1 + (i - (hi + 1)) = i by omega, List.getElem?_eq_getElem hi2,
      List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  rcases Nat.lt_or_ge p lo with hplo | hplo
  · rcases Nat.lt_or_ge q lo with hqlo | hqlo
    · rw [hT p hplo (by omega), hT q hqlo hq]
      refine hS p q hpq (by omega) fun r hr => ?_
      simp at hr; rcases hr with hr | hr
      · exact hnrs r hr
      · subst hr; simp; omega
    · rcases Nat.lt_or_ge hi q with hqhi | hqhi
      · rw [hT p hplo (by omega), hD q hqhi hq]
        refine hS p q hpq (by omega) fun r hr => ?_
        simp at hr; rcases hr with hr | hr
        · exact hnrs r hr
        · subst hr; simp; omega
      · obtain ⟨x, hx1, hx2, hx, hxv⟩ := qs_seg_mem hlen ht hd hp hqlo hqhi h3
        rw [hT p hplo (by omega), hxv]
        refine hS p x (by omega) hx fun r hr => ?_
        simp at hr; rcases hr with hr | hr
        · have := hrs r hr; omega
        · subst hr; simp; omega
  · rcases Nat.lt_or_ge hi p with hphi | hphi
    · rw [hD p hphi (by omega), hD q (by omega) hq]
      refine hS p q hpq (by omega) fun r hr => ?_
      simp at hr; rcases hr with hr | hr
      · exact hnrs r hr
      · subst hr; simp; omega
    · rcases Nat.lt_or_ge hi q with hqhi | hqhi
      · obtain ⟨x, hx1, hx2, hx, hxv⟩ := qs_seg_mem hlen ht hd hp hplo hphi h3
        rw [hD q hqhi hq, hxv]
        refine hS x q (by omega) (by omega) fun r hr => ?_
        simp at hr; rcases hr with hr | hr
        · have := hrs r hr; omega
        · subst hr; simp; omega
      · have hpp1 : p ≤ pp := by omega
        have hpp2 : pp ≤ q := by omega
        rcases Nat.lt_or_eq_of_le hpp1 with hp1 | hp1
        · rcases Nat.lt_or_eq_of_le hpp2 with hp2 | hp2
          · exact Int.le_trans (hleft p hp1 hplo) (hright q hqhi hp2)
          · subst hp2; exact hleft p hp1 hplo
        · subst hp1; exact hright q hqhi (by omega)

def qsInner : Cmd :=
  WHILE (V "q" <? V "hi") (
    WHEN (LHL.A "a" (V "q") <=? V "piv") (
      "s" ::= V "s" + 1 ;;
      "t" ::= LHL.A "a" (V "s") ;;
      "a"⟦V "s"⟧ ::= LHL.A "a" (V "q") ;;
      "a"⟦V "q"⟧ ::= V "t") ;;
    "q" ::= V "q" + 1)

theorem qs_inner {F} {a0 : List Int} {N : Nat} {LO HI PIV : Int} {σ : State} {Q : State → Prop}
    (hA : σ.glob.arrs "a" = a0) (hAl : a0.length = N) (h0 : 0 ≤ LO) (h1 : LO < HI) (h2 : HI < N)
    (hhi : σ.loc "hi" = HI) (hpiv : σ.loc "piv" = PIV) (hPIV : a0[HI.toNat]'(by omega) = PIV)
    (hs : σ.loc "s" = LO - 1) (hq : σ.loc "q" = LO)
    (hQ : ∀ τ, τ.glob.vars = σ.glob.vars → τ.glob.arrs "stk" = σ.glob.arrs "stk" →
      τ.loc "lo" = σ.loc "lo" → τ.loc "hi" = HI → τ.loc "sp" = σ.loc "sp" →
      (τ.glob.arrs "a").length = N → (τ.glob.arrs "a").Perm a0 →
      (τ.glob.arrs "a").take LO.toNat = a0.take LO.toNat →
      (τ.glob.arrs "a").drop (HI.toNat + 1) = a0.drop (HI.toNat + 1) →
      LO - 1 ≤ τ.loc "s" → τ.loc "s" < HI →
      (∀ hh : HI.toNat < (τ.glob.arrs "a").length, (τ.glob.arrs "a")[HI.toNat] = PIV) →
      (∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), LO ≤ x → (x : Int) ≤ τ.loc "s" → (τ.glob.arrs "a")[x] ≤ PIV) →
      (∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), τ.loc "s" < (x : Int) → (x : Int) < HI → PIV < (τ.glob.arrs "a")[x]) →
      Q τ) :
    Wp F qsInner Q σ := by
  refine wp_while (fun τ => τ.glob.vars = σ.glob.vars ∧ τ.glob.arrs "stk" = σ.glob.arrs "stk" ∧
      τ.loc "lo" = σ.loc "lo" ∧ τ.loc "hi" = HI ∧ τ.loc "sp" = σ.loc "sp" ∧ τ.loc "piv" = PIV ∧
      (τ.glob.arrs "a").length = N ∧ (τ.glob.arrs "a").Perm a0 ∧
      (τ.glob.arrs "a").take LO.toNat = a0.take LO.toNat ∧
      (τ.glob.arrs "a").drop (HI.toNat + 1) = a0.drop (HI.toNat + 1) ∧
      LO - 1 ≤ τ.loc "s" ∧ τ.loc "s" < τ.loc "q" ∧ τ.loc "q" ≤ HI ∧
      (∀ hh : HI.toNat < (τ.glob.arrs "a").length, (τ.glob.arrs "a")[HI.toNat] = PIV) ∧
      (∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), LO ≤ x → (x : Int) ≤ τ.loc "s" → (τ.glob.arrs "a")[x] ≤ PIV) ∧
      (∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), τ.loc "s" < (x : Int) → (x : Int) < τ.loc "q" →
        PIV < (τ.glob.arrs "a")[x]))
    ⟨rfl, rfl, rfl, hhi, rfl, hpiv, by rw [hA]; exact hAl, by rw [hA], by rw [hA], by rw [hA],
      by omega, by omega, by omega, by simp [hA, hPIV], fun x hx h1 h2 => by omega,
      fun x hx h1 h2 => by omega⟩ ?_
  rintro τ ⟨hg, hstk, hlo, hhi', hsp, hpiv', hal, hP, ht, hd, hs1, hs2, hq2, hH, hL, hR⟩
  simp only [evalBExpr, evalExpr, hhi', IntCmpOp.apply]
  by_cases hlt : τ.loc "q" < HI
  · simp only [hlt, decide_true]
    have hq0 : 0 ≤ τ.loc "q" := by omega
    have hqb : (τ.glob.arrs "a").length > (τ.loc "q").toNat := by omega
    by_cases hle : (τ.glob.arrs "a")[(τ.loc "q").toNat] ≤ PIV
    · have hs0 : 0 ≤ τ.loc "s" + 1 := by omega
      have hsb : (τ.loc "s" + 1).toNat < (τ.glob.arrs "a").length := by omega
      simp only [wp_seq, wp_ite, wp_lassign, wp_store, wp_skip]
      simp [hpiv', hq0, List.getElem?_eq_getElem hqb, hle, hs0, List.getElem?_eq_getElem hsb]
      have hij : (τ.loc "s" + 1).toNat ≤ (τ.loc "q").toNat := by omega
      refine ⟨by omega, by omega, hg, hstk, hlo, hhi', hsp, hal, (List.set_set_perm hsb hqb).trans hP,
        ?_, ?_, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]; exact ht
      · rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]; exact hd
      · intro hh
        rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; exact hH _
      · intro x hx h1 h2
        rw [List.getElem_set]
        split
        · rename_i hxe
          have e : (τ.loc "s" + 1).toNat = (τ.loc "q").toNat := by omega
          simp only [e]; exact hle
        · rw [List.getElem_set]
          split
          · exact hle
          · exact hL x (by simpa using hx) h1 (by omega)
      · intro x hx h1 h2
        rw [List.getElem_set]
        split
        · exact hR _ hsb (by omega) (by omega)
        · rw [List.getElem_set_ne (by omega)]
          exact hR x (by simpa using hx) (by omega) (by omega)
    · simp only [wp_seq, wp_ite, wp_lassign, wp_store, wp_skip]
      simp [hpiv', hq0, List.getElem?_eq_getElem hqb, hle]
      refine ⟨hg, hstk, hlo, hhi', hsp, hal, hP, ht, hd, hs1, by omega, by omega, hH, hL, ?_⟩
      intro x hx h1 h2
      by_cases hxq : (x : Int) = τ.loc "q"
      · have e : x = (τ.loc "q").toNat := by omega
        subst e; omega
      · exact hR x hx h1 (by omega)
  · simp only [hlt, decide_false]
    have e : τ.loc "q" = HI := by omega
    exact hQ τ hg hstk hlo hhi' hsp hal hP ht hd hs1 (by omega) hH hL (fun x hx h1 h2 => hR x hx h1 (by omega))

def qsInv (gv : GVar → Int) (A0 : List Int) (N : Nat) (τ : State) : Prop :=
  τ.glob.vars = gv ∧ (τ.glob.arrs "a").length = N ∧ (τ.glob.arrs "a").Perm A0 ∧
    (τ.glob.arrs "stk").length = 2 * N + 4 ∧
    ∃ rs : List (Int × Int), (τ.glob.arrs "stk").take (τ.loc "sp").toNat = qsFlat rs ∧
      τ.loc "sp" = 2 * rs.length ∧ (∀ r ∈ rs, 0 ≤ r.1 ∧ r.1 ≤ r.2 + 1 ∧ r.2 < N) ∧
      rs.Pairwise (fun r s => r.2 + 2 ≤ s.1) ∧ QsS (τ.glob.arrs "a") rs

def qsRest : Cmd :=
  ("t" ::= LHL.A "a" (V "s" + 1) ;;
   "a"⟦V "s" + 1⟧ ::= LHL.A "a" (V "hi") ;;
   "a"⟦V "hi"⟧ ::= V "t") ;;
  "pp" ::= V "s" + 1 ;;
  "stk"⟦V "sp"⟧ ::= V "lo" ;;
  "stk"⟦V "sp" + 1⟧ ::= V "pp" - 1 ;;
  "sp" ::= V "sp" + 2 ;;
  "stk"⟦V "sp"⟧ ::= V "pp" + 1 ;;
  "stk"⟦V "sp" + 1⟧ ::= V "hi" ;;
  "sp" ::= V "sp" + 2

theorem qs_rest {F} {gv : GVar → Int} {A0 a0 S0 : List Int} {N lo hi : Nat} {rs : List (Int × Int)}
    {PIV : Int} {τ : State}
    (hg : τ.glob.vars = gv) (hS0 : τ.glob.arrs "stk" = S0) (hS0l : S0.length = 2 * N + 4)
    (hS0t : S0.take (2 * rs.length) = qsFlat rs)
    (hrsb : ∀ r ∈ rs, 0 ≤ r.1 ∧ r.1 ≤ r.2 + 1 ∧ r.2 < N)
    (hrsp : rs.Pairwise (fun r s => r.2 + 2 ≤ s.1)) (hrsl : ∀ r ∈ rs, r.2 + 2 ≤ (lo : Int))
    (ha0l : a0.length = N) (ha0p : a0.Perm A0) (ha0S : QsS a0 (rs ++ [((lo : Int), (hi : Int))]))
    (h1 : lo < hi) (h2 : hi < N)
    (hlo : τ.loc "lo" = lo) (hhi : τ.loc "hi" = hi) (hsp : τ.loc "sp" = 2 * rs.length)
    (hal : (τ.glob.arrs "a").length = N) (hP : (τ.glob.arrs "a").Perm a0)
    (ht : (τ.glob.arrs "a").take lo = a0.take lo)
    (hd : (τ.glob.arrs "a").drop (hi + 1) = a0.drop (hi + 1))
    (hs1 : (lo : Int) - 1 ≤ τ.loc "s") (hs2 : τ.loc "s" < hi)
    (hH : ∀ hh : hi < (τ.glob.arrs "a").length, (τ.glob.arrs "a")[hi] = PIV)
    (hL : ∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), (lo : Int) ≤ x → (x : Int) ≤ τ.loc "s" →
      (τ.glob.arrs "a")[x] ≤ PIV)
    (hR : ∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), τ.loc "s" < (x : Int) → (x : Int) < hi →
      PIV < (τ.glob.arrs "a")[x]) :
    Wp F qsRest (qsInv gv A0 N) τ := by
  obtain ⟨P, hPs⟩ : ∃ P : Nat, τ.loc "s" + 1 = P := ⟨(τ.loc "s" + 1).toNat, by omega⟩
  have hdep := qs_depth rs 0 lo (by omega) (fun r hr => by
    have := hrsb r hr; have := hrsl r hr; omega) hrsp
  have hPb : P < (τ.glob.arrs "a").length := by omega
  have hhb : hi < (τ.glob.arrs "a").length := by omega
  unfold qsRest
  simp only [wp_seq, wp_lassign, wp_store]
  simp [hPs, hhi, hlo, hsp, List.getElem?_eq_getElem hPb, List.getElem?_eq_getElem hhb, hS0]
  have e0 : (2 * (rs.length : Int)).toNat = 2 * rs.length := by omega
  have e1 : (2 * (rs.length : Int) + 1).toNat = 2 * rs.length + 1 := by omega
  have e2 : (2 * (rs.length : Int) + 2).toNat = 2 * rs.length + 2 := by omega
  have e3 : (2 * (rs.length : Int) + 2 + 1).toNat = 2 * rs.length + 2 + 1 := by omega
  have e4 : (2 * (rs.length : Int) + 2 + 2).toNat = 2 * rs.length + 2 + 2 := by omega
  simp only [e0, e1, e2, e3]
  refine ⟨hPb, hhb, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have hvP : (((τ.glob.arrs "a").set P (τ.glob.arrs "a")[hi]).set hi (τ.glob.arrs "a")[P])[P]'(by
      simp; omega) = PIV := by
    rw [List.getElem_set]
    split
    · rename_i h; subst h; exact hH _
    · rw [List.getElem_set_self]; exact hH _
  refine ⟨by simpa using hg, by simp [hal], ?_, by simp [hS0l],
    rs ++ [((lo : Int), (P : Int) - 1), ((P : Int) + 1, (hi : Int))], ?_, ?_, ?_, ?_, ?_⟩
  · simp; exact (List.set_set_perm hPb hhb).trans (hP.trans ha0p)
  · simp
    rw [e4, qs_push (qs_push hS0t (by omega)) (by simp; omega),
      show rs ++ [((lo : Int), (P : Int) - 1), ((P : Int) + 1, (hi : Int))]
        = rs ++ [((lo : Int), (P : Int) - 1)] ++ [((P : Int) + 1, (hi : Int))] by simp,
      qsFlat_append, qsFlat_append]
  · simp; omega
  · intro r hr
    simp at hr
    rcases hr with hr | hr | hr
    · exact hrsb r hr
    · subst hr; simp; omega
    · subst hr; simp; omega
  · rw [List.pairwise_append]
    refine ⟨hrsp, by simp; omega, ?_⟩
    intro r hr s hs
    have := hrsl r hr
    simp at hs
    rcases hs with hs | hs <;> subst hs <;> simp <;> omega
  · simp only [upd, GAVar.mk.injEq, String.reduceEq, ite_false, ite_true]
    refine qsS_step (by simp [hal, ha0l]) (by omega) (by omega) (by omega) ha0S hrsl ?_ ?_
      ((List.set_set_perm hPb hhb).trans hP) ?_ ?_
    · rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]; exact ht
    · rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]; exact hd
    · intro x hx h1
      rw [hvP, List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      exact hL x (by omega) (by omega) (by omega)
    · intro y hy h1
      rw [hvP, List.getElem_set]
      split
      · exact Int.le_of_lt (hR P hPb (by omega) (by omega))
      · rw [List.getElem_set_ne (by omega)]
        exact Int.le_of_lt (hR y (by omega) (by omega) (by omega))

def qsBody : Cmd :=
  "hi" ::= LHL.A "stk" (V "sp" - 1) ;;
  "lo" ::= LHL.A "stk" (V "sp" - 2) ;;
  "sp" ::= V "sp" - 2 ;;
  WHEN (V "lo" <? V "hi") (
    "piv" ::= LHL.A "a" (V "hi") ;;
    "s" ::= V "lo" - 1 ;;
    ("q" ::= V "lo" ;; qsInner) ;;
    qsRest)

def qsMain : Cmd := WHILE (V "sp" >? 0) qsBody

open LHL.Bench.Textbook.QuickSortIter in
theorem qs_main_loop {F} {gv : GVar → Int} {A0 : List Int} {N : Nat} (hn : gv "n" = N) :
    ∀ σ, qsInv gv A0 N σ →
      Wp F qsMain (fun σ => Sorted (σ.glob.arrs "a") ∧ (σ.glob.arrs "a").Perm A0) σ := by
  intro σ hσ
  refine wp_while (qsInv gv A0 N) hσ ?_
  rintro τ ⟨hg, hal, hP, hsl, rs, hst, hsp, hrsb, hrsp, hS⟩
  simp only [evalBExpr, evalExpr, IntCmpOp.apply]
  by_cases hpos : τ.loc "sp" > 0
  · simp only [hpos, decide_true]
    rcases List.eq_nil_or_concat rs with hrs | ⟨rs', ⟨l, h⟩, hrs⟩
    · subst hrs; simp at hsp; omega
    subst hrs
    simp only [List.concat_eq_append] at hst hsp hrsb hrsp hS
    rw [qsFlat_append] at hst
    simp at hsp
    have hdep := qs_depth (rs' ++ [(l, h)]) 0 (N + 1) (by omega)
      (fun r hr => by have := hrsb r hr; omega) hrsp
    simp at hdep
    obtain ⟨hb1, hb2, hv1, hv2, hst'⟩ := qs_take_pop (by rw [hsl]; omega) hst
    have i1 : (τ.loc "sp").toNat - 1 = (τ.loc "sp" - 1).toNat := by omega
    have i2 : (τ.loc "sp").toNat - 2 = (τ.loc "sp" - 2).toNat := by omega
    have hr1 : (τ.glob.arrs "stk")[(τ.loc "sp" - 1).toNat]? = some h := by
      rw [← i1, List.getElem?_eq_getElem hb2, hv2]
    have hr2 : (τ.glob.arrs "stk")[(τ.loc "sp" - 2).toNat]? = some l := by
      rw [← i2, List.getElem?_eq_getElem hb1, hv1]
    have hr1' : (τ.glob.arrs "stk")[(τ.loc "sp").toNat - 1]? = some h := by
      rw [List.getElem?_eq_getElem hb2, hv2]
    have hr2' : (τ.glob.arrs "stk")[(τ.loc "sp").toNat - 2]? = some l := by
      rw [List.getElem?_eq_getElem hb1, hv1]
    have hs1 : 1 ≤ τ.loc "sp" := by omega
    have hs2 : 2 ≤ τ.loc "sp" := by omega
    unfold qsBody
    simp only [wp_seq, wp_lassign, wp_ite, wp_skip]
    simp [hr2, hr1', hs1, hs2]
    have hlh0 := hrsb (l, h) (by simp)
    simp at hlh0
    have hrs'b : ∀ r ∈ rs', 0 ≤ r.1 ∧ r.1 ≤ r.2 + 1 ∧ r.2 < N := fun r hr => hrsb r (by simp [hr])
    have hrs'p : rs'.Pairwise (fun r s => r.2 + 2 ≤ s.1) :=
      List.Pairwise.sublist (List.sublist_append_left _ _) hrsp
    have hrs'l : ∀ r ∈ rs', r.2 + 2 ≤ l := by
      rw [List.pairwise_append] at hrsp
      intro r hr; exact hrsp.2.2 r hr (l, h) (by simp)
    have hst2 : (τ.glob.arrs "stk").take (2 * rs'.length) = qsFlat rs' := by
      rw [← hst']; congr 1; omega
    by_cases hlh : l < h
    · simp only [hlh, decide_true]
      obtain ⟨lo, rfl⟩ : ∃ lo : Nat, l = lo := ⟨l.toNat, by omega⟩
      obtain ⟨hi, rfl⟩ : ∃ hi : Nat, h = hi := ⟨h.toNat, by omega⟩
      have hhb : hi < (τ.glob.arrs "a").length := by omega
      simp [List.getElem?_eq_getElem hhb]
      refine qs_inner (a0 := τ.glob.arrs "a") (LO := lo) (HI := hi)
        (PIV := (τ.glob.arrs "a")[hi]) rfl hal (by omega) (by omega)
        (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) ?_
      intro τ2 hg2 hstk2 hlo2 hhi2 hsp2 hal2 hP2 ht2 hd2 hs12 hs22 hH2 hL2 hR2
      refine qs_rest (rs := rs') (a0 := τ.glob.arrs "a") (S0 := τ.glob.arrs "stk") (lo := lo) (hi := hi)
        (hg2.trans hg) hstk2 hsl hst2 hrs'b hrs'p hrs'l hal hP hS (by omega) (by omega)
        (by simpa using hlo2) hhi2 (by simp at hsp2; omega) hal2 hP2 (by simpa using ht2)
        (by simpa using hd2) hs12 hs22 (by simpa using hH2) hL2 hR2
    · simp only [hlh, decide_false]
      refine ⟨hg, hal, hP, hsl, rs', ?_, by simp; omega, hrs'b, hrs'p, qsS_pop hS (by omega)⟩
      simp
      rw [← hst2]; congr 1; omega
  · simp only [hpos, decide_false]
    rcases List.eq_nil_or_concat rs with hrs | ⟨rs', r, hrs⟩
    · subst hrs
      exact ⟨qsS_sorted hS, hP⟩
    · subst hrs; simp at hsp; omega

open LHL.Bench.Textbook.QuickSortIter in
theorem quickSortIter_ok : LHL.WP.ProgramProvable LHL.Bench.Textbook.QuickSortIter.spec LHL.Bench.Textbook.QuickSortIter.program := by
  refine provable_of_wp rfl fun σ₀ hentry hpre => ?_
  obtain ⟨gv, contents, rfl, -⟩ := hentry
  simp only [spec, LenIs, State.gv, State.arr] at hpre ⊢
  obtain ⟨⟨hn0, hal⟩, hsl⟩ := hpre
  obtain ⟨N, hN⟩ : ∃ N : Nat, gv "n" = N := ⟨(gv "n").toNat, by omega⟩
  rw [hN] at hal hsl
  simp only [Int.toNat_natCast] at hal hsl
  have loop := qs_main_loop (F := program.table) (A0 := contents "a") hN
  simp only [mainBody, wp_seq, wp_lassign, wp_ite, wp_store, wp_skip]
  simp only [evalExpr, evalBExpr, IntCmpOp.apply]
  by_cases h1 : (N : Int) > 1
  · simp [h1, hN]
    refine ⟨by omega, by omega, LHL.WP.WpD.okOnly_mono (loop _ ?_) (fun σ h => h)⟩
    refine ⟨rfl, by simpa using hal, by simp, by simp [hsl], [(0, (N : Int) - 1)], ?_, by simp, ?_,
      by simp, ?_⟩
    · simp [qsFlat]
      have := qs_push (L := contents "stk") (n := 0) (l := 0) (h := (N : Int) - 1) (X := []) (by simp)
        (by omega)
      simpa using this
    · intro r hr; simp at hr; subst hr; simp; omega
    · simp
      have := qsS_init (a := contents "a")
      rw [hal] at this
      exact this
  · simp [h1, hN]
    refine LHL.WP.WpD.okOnly_mono (loop _ ?_) (fun σ h => h)
    refine ⟨rfl, by simpa using hal, by simp, by simp [hsl], [], by simp [qsFlat], by simp, by simp,
      by simp, ?_⟩
    intro p q hpq hq; simp at hq; omega
-- !task @end

end LHL.Task
