import LHL.WP.WPHelpers
import LHL.Bench.Textbook.QuickSortRec

set_option maxHeartbeats 4000000

namespace LHL.Task
open LHL LHL.Bench.Textbook

-- !task @start

/-- `a'` is `a` with `a[l..u)` sorted in place: same length, a permutation,
    the entries outside `[l, u)` untouched, and `a'[l..u)` non-decreasing. -/
def QsDone (a a' : List Int) (l u : Nat) : Prop :=
  a'.length = a.length ∧ a'.Perm a ∧ a'.take l = a.take l ∧ a'.drop u = a.drop u ∧
    ∀ i j (hij : i < j) (hj : j < a'.length), l ≤ i → j < u → a'[i]'(by omega) ≤ a'[j]

theorem qs_take_get {a a' : List Int} {l k : Nat} (ht : a'.take l = a.take l) (hk : k < l)
    (hk' : k < a'.length) (hlen : a'.length = a.length) : a'[k] = a[k]'(by omega) := by
  have := congrArg (fun L => L[k]?) ht
  simp only [List.getElem?_take, hk, ite_true] at this
  rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem (by omega)] at this
  simpa using this

theorem qs_drop_get {a a' : List Int} {u k : Nat} (hd : a'.drop u = a.drop u) (hk : u ≤ k)
    (hk' : k < a'.length) (hlen : a'.length = a.length) : a'[k] = a[k]'(by omega) := by
  have := congrArg (fun L => L[k - u]?) hd
  simp only [List.getElem?_drop] at this
  rw [show u + (k - u) = k by omega, List.getElem?_eq_getElem hk',
    List.getElem?_eq_getElem (by omega)] at this
  simpa using this

theorem qs_take_mono {a a' : List Int} {l m : Nat} (ht : a'.take m = a.take m) (h : l ≤ m) :
    a'.take l = a.take l := by
  have := congrArg (List.take l) ht
  simpa [List.take_take, Nat.min_eq_left h] using this

theorem qs_drop_mono {a a' : List Int} {m u : Nat} (hd : a'.drop m = a.drop m) (h : m ≤ u) :
    a'.drop u = a.drop u := by
  have := congrArg (List.drop (u - m)) hd
  simpa [List.drop_drop, Nat.add_sub_cancel' h, Nat.sub_add_cancel h] using this

theorem qs_seg_mem {a a' : List Int} {l u k : Nat} (hlen : a'.length = a.length)
    (ht : a'.take l = a.take l) (hd : a'.drop u = a.drop u) (hp : a'.Perm a)
    (h1 : l ≤ k) (h2 : k < u) (h3 : u ≤ a.length) :
    ∃ x, l ≤ x ∧ x < u ∧ ∃ hx : x < a.length, a'[k]'(by omega) = a[x] := by
  have split : ∀ L : List Int, L = L.take l ++ ((L.take u).drop l ++ L.drop u) := by
    intro L
    rw [← List.append_assoc]
    conv => lhs; rw [← List.take_append_drop u L]
    congr 1
    have : L.take l = (L.take u).take l := by rw [List.take_take]; congr 1; omega
    rw [this, List.take_append_drop]
  have hseg : ((a'.take u).drop l).Perm ((a.take u).drop l) := by
    have hp' := hp
    rw [split a', split a, ht, hd, List.perm_append_left_iff, List.perm_append_right_iff] at hp'
    exact hp'
  have hmem : a'[k]'(by omega) ∈ (a'.take u).drop l := by
    rw [List.mem_iff_getElem]
    refine ⟨k - l, by simp; omega, ?_⟩
    simp [List.getElem_drop, List.getElem_take]
    congr 1; omega
  obtain ⟨m, hm, hmv⟩ := List.mem_iff_getElem.mp (hseg.mem_iff.mp hmem)
  simp at hm
  refine ⟨l + m, by omega, by omega, by omega, ?_⟩
  rw [← hmv]
  simp [List.getElem_drop, List.getElem_take]

/-- The two recursive calls after the partition: `a1` is partitioned around
    `a1[P] = PIV`, the first call sorts `[l, P)`, the second `[P+1, u)`. -/
theorem qs_combine {a0 a1 a2 a3 : List Int} {l u P : Nat} {PIV : Int} (hlP : l ≤ P) (hPu : P < u)
    (hu : u ≤ a0.length)
    (h1l : a1.length = a0.length) (h1p : a1.Perm a0) (h1t : a1.take l = a0.take l)
    (h1d : a1.drop u = a0.drop u) (hPv : ∀ h : P < a1.length, a1[P] = PIV)
    (hL : ∀ x (hx : x < a1.length), l ≤ x → x < P → a1[x] ≤ PIV)
    (hR : ∀ y (hy : y < a1.length), P < y → y < u → PIV ≤ a1[y])
    (h2 : QsDone a1 a2 l P) (h3 : QsDone a2 a3 (P + 1) u) : QsDone a0 a3 l u := by
  obtain ⟨h2l, h2p, h2t, h2d, h2s⟩ := h2
  obtain ⟨h3l, h3p, h3t, h3d, h3s⟩ := h3
  refine ⟨by omega, h3p.trans (h2p.trans h1p), ?_, ?_, ?_⟩
  · rw [qs_take_mono h3t (by omega), h2t, h1t]
  · rw [h3d, qs_drop_mono h2d (by omega), h1d]
  have vP : ∀ h : P < a3.length, a3[P] = PIV := by
    intro h
    rw [qs_take_get h3t (by omega) h h3l, qs_drop_get h2d (by omega) (by omega) h2l]
    exact hPv _
  have vL : ∀ k (hk : k < a3.length), l ≤ k → k < P → a3[k] ≤ PIV := by
    intro k hk h1 h2
    rw [qs_take_get h3t (by omega) hk h3l]
    obtain ⟨x, hx1, hx2, hx, hxv⟩ := qs_seg_mem h2l h2t h2d h2p h1 h2 (by omega)
    rw [hxv]; exact hL x hx hx1 hx2
  have vR : ∀ k (hk : k < a3.length), P < k → k < u → PIV ≤ a3[k] := by
    intro k hk h1 h2
    obtain ⟨y, hy1, hy2, hy, hyv⟩ := qs_seg_mem h3l h3t h3d h3p (by omega : P + 1 ≤ k) h2
      (by omega)
    rw [hyv, qs_drop_get h2d (by omega) hy h2l]
    exact hR y (by omega) (by omega) hy2
  intro i j hij hj hi hju
  rcases Nat.lt_or_ge j P with hjP | hjP
  · rw [qs_take_get h3t (by omega) (by omega) h3l, qs_take_get h3t (by omega) hj h3l]
    exact h2s i j hij (by omega) hi hjP
  · rcases Nat.lt_or_ge P i with hPi | hPi
    · exact h3s i j hij hj (by omega) hju
    · have hi' : a3[i]'(by omega) ≤ PIV := by
        rcases Nat.lt_or_eq_of_le hPi with h | h
        · exact vL i (by omega) hi h
        · subst h; exact Int.le_of_eq (vP _)
      have hj' : PIV ≤ a3[j] := by
        rcases Nat.lt_or_eq_of_le hjP with h | h
        · exact vR j hj h hju
        · subst h; exact Int.le_of_eq (vP _).symm
      exact Int.le_trans hi' hj'


/-! ### The fall-through fragment of `WpD` under a contract table -/

/-- A derivation of `c` from `σ` that falls through into `Q`. -/
def Wp (F : ProcTable) (Γ : Contracts) (c : Cmd) (Q : State → Prop) (σ : State) : Prop :=
  LHL.WP.WpD F Γ c (LHL.WP.okOnly Q) σ

theorem wp_skip {F Γ Q σ} : Wp F Γ .skip Q σ ↔ Q σ := LHL.WP.WpD.skip_iff

theorem wp_lassign {F Γ x e Q σ} :
    Wp F Γ (.lassign x e) Q σ ↔
      match evalExpr e σ with
      | .ok v => Q (σ.updLocal x v)
      | .error _ => False := by
  rw [Wp, LHL.WP.WpD.lassign_iff]; split <;> simp_all [LHL.WP.okOnly]

theorem wp_store {F Γ ga idx val Q σ} :
    Wp F Γ (.store ga idx val) Q σ ↔
      match evalExpr idx σ, evalExpr val σ with
      | .ok i, .ok v =>
          0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length ∧
            Q (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))
      | _, _ => False := by
  rw [Wp, LHL.WP.WpD.store_iff]; split <;> simp_all [LHL.WP.okOnly]

theorem wp_seq {F Γ c₁ c₂ Q σ} : Wp F Γ (.seq c₁ c₂) Q σ ↔ Wp F Γ c₁ (Wp F Γ c₂ Q) σ := by
  rw [Wp, LHL.WP.WpD.seq_iff, LHL.WP.onOk_okOnly]; rfl

theorem wp_ite {F Γ b c₁ c₂ Q σ} :
    Wp F Γ (.ite b c₁ c₂) Q σ ↔
      match evalBExpr b σ with
      | .ok true => Wp F Γ c₁ Q σ
      | .ok false => Wp F Γ c₂ Q σ
      | .error _ => False := by
  rw [Wp, LHL.WP.WpD.ite_iff]; split <;> simp_all [Wp]

theorem wp_while {F Γ b c Q σ} (I : State → Prop) (h0 : I σ)
    (hstep : ∀ σ, I σ →
      match evalBExpr b σ with
      | .ok true => Wp F Γ c I σ
      | .ok false => Q σ
      | .error _ => False) :
    Wp F Γ (.whileDo b c) Q σ := by
  refine LHL.WP.WpD.whileInv I h0 fun τ hτ => ?_
  have h := hstep τ hτ
  split at h
  · exact ⟨true, ‹_›, fun _ => by rwa [LHL.WP.onOk_okOnly], fun h' => absurd h' (by decide)⟩
  · exact ⟨false, ‹_›, fun h' => absurd h' (by decide), fun _ => h⟩
  · exact h.elim

attribute [local simp] evalExpr evalBExpr IntCmpOp.apply IntBinOp.apply IntUnOp.apply
  State.updLocal State.updArr upd

/-! ### The contract of `qsort` -/

/-- Called on `[l, u)` (arguments `l` and `u - 1`) inside the array. -/
def qsPre (i : InitialState) : Prop :=
  ∃ l u : Nat, i.2 = [(l : Int), (u : Int) - 1] ∧ l ≤ u ∧ u ≤ (i.1.arrs "a").length

/-- On return `a[l..u)` is sorted in place (`QsDone`). -/
def qsPost (i : InitialState) (γ' : GlobalState) : Prop :=
  ∀ l u : Nat, i.2 = [(l : Int), (u : Int) - 1] → QsDone (i.1.arrs "a") (γ'.arrs "a") l u

def qsSpecs : List (PName × Contract) := [("qsort", Contract.void qsPre qsPost)]

abbrev QF : ProcTable := QuickSortRec.program.table
abbrev QΓ : Contracts := specContracts QF qsSpecs

theorem wp_qcall {args : List Expr} {σ : State} {Q : State → Prop} {l u : Nat}
    (ha : evalArgs args σ = .ok [(l : Int), (u : Int) - 1]) (hlu : l ≤ u)
    (hu : u ≤ (σ.glob.arrs "a").length)
    (h : ∀ γ', QsDone (σ.glob.arrs "a") (γ'.arrs "a") l u → Q { glob := γ', loc := σ.loc }) :
    Wp QF QΓ (.call "qsort" args) Q σ :=
  LHL.WP.WpD.call_void (specs := qsSpecs) rfl ha rfl rfl ⟨l, u, rfl, hlu, hu⟩
    fun γ' hp => h γ' (hp l u rfl)

def qsInner : Cmd :=
  WHILE (V "q" <? V "hi") (
    WHEN (LHL.A "a" (V "q") <=? V "piv") (
      "s" ::= V "s" + 1 ;;
      "t" ::= LHL.A "a" (V "s") ;;
      "a"⟦V "s"⟧ ::= LHL.A "a" (V "q") ;;
      "a"⟦V "q"⟧ ::= V "t") ;;
    "q" ::= V "q" + 1)

theorem qs_inner {F Γ} {a0 : List Int} {N : Nat} {LO HI PIV : Int} {σ : State} {Q : State → Prop}
    (hA : σ.glob.arrs "a" = a0) (hAl : a0.length = N) (h0 : 0 ≤ LO) (h1 : LO < HI) (h2 : HI < N)
    (hhi : σ.loc "hi" = HI) (hpiv : σ.loc "piv" = PIV) (hPIV : a0[HI.toNat]'(by omega) = PIV)
    (hs : σ.loc "s" = LO - 1) (hq : σ.loc "q" = LO)
    (hQ : ∀ τ, τ.loc "lo" = σ.loc "lo" → τ.loc "hi" = HI →
      (τ.glob.arrs "a").length = N → (τ.glob.arrs "a").Perm a0 →
      (τ.glob.arrs "a").take LO.toNat = a0.take LO.toNat →
      (τ.glob.arrs "a").drop (HI.toNat + 1) = a0.drop (HI.toNat + 1) →
      LO - 1 ≤ τ.loc "s" → τ.loc "s" < HI →
      (∀ hh : HI.toNat < (τ.glob.arrs "a").length, (τ.glob.arrs "a")[HI.toNat] = PIV) →
      (∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), LO ≤ x → (x : Int) ≤ τ.loc "s" →
        (τ.glob.arrs "a")[x] ≤ PIV) →
      (∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), τ.loc "s" < (x : Int) → (x : Int) < HI →
        PIV < (τ.glob.arrs "a")[x]) →
      Q τ) :
    Wp F Γ qsInner Q σ := by
  refine wp_while (fun τ =>
      τ.loc "lo" = σ.loc "lo" ∧ τ.loc "hi" = HI ∧ τ.loc "piv" = PIV ∧
      (τ.glob.arrs "a").length = N ∧ (τ.glob.arrs "a").Perm a0 ∧
      (τ.glob.arrs "a").take LO.toNat = a0.take LO.toNat ∧
      (τ.glob.arrs "a").drop (HI.toNat + 1) = a0.drop (HI.toNat + 1) ∧
      LO - 1 ≤ τ.loc "s" ∧ τ.loc "s" < τ.loc "q" ∧ τ.loc "q" ≤ HI ∧
      (∀ hh : HI.toNat < (τ.glob.arrs "a").length, (τ.glob.arrs "a")[HI.toNat] = PIV) ∧
      (∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), LO ≤ x → (x : Int) ≤ τ.loc "s" →
        (τ.glob.arrs "a")[x] ≤ PIV) ∧
      (∀ (x : Nat) (hx : x < (τ.glob.arrs "a").length), τ.loc "s" < (x : Int) → (x : Int) < τ.loc "q" →
        PIV < (τ.glob.arrs "a")[x]))
    ⟨rfl, hhi, hpiv, by rw [hA]; exact hAl, by rw [hA], by rw [hA], by rw [hA],
      by omega, by omega, by omega, by simp [hA, hPIV], fun x hx h1 h2 => by omega,
      fun x hx h1 h2 => by omega⟩ ?_
  rintro τ ⟨hlo, hhi', hpiv', hal, hP, ht, hd, hs1, hs2, hq2, hH, hL, hR⟩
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
      refine ⟨by omega, by omega, hlo, hhi', hal, (List.set_set_perm hsb hqb).trans hP,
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
      refine ⟨hlo, hhi', hal, hP, ht, hd, hs1, by omega, by omega, hH, hL, ?_⟩
      intro x hx h1 h2
      by_cases hxq : (x : Int) = τ.loc "q"
      · have e : x = (τ.loc "q").toNat := by omega
        subst e; omega
      · exact hR x hx h1 (by omega)
  · simp only [hlt, decide_false]
    have e : τ.loc "q" = HI := by omega
    exact hQ τ hlo hhi' hal hP ht hd hs1 (by omega) hH hL (fun x hx h1 h2 => hR x hx h1 (by omega))


theorem qsort_body {σ : State} {a0 : List Int} {l u : Nat} (hlo : σ.loc "lo" = l)
    (hhi : σ.loc "hi" = (u : Int) - 1) (hA : σ.glob.arrs "a" = a0) (hlu : l ≤ u)
    (hu : u ≤ a0.length) :
    Wp QF QΓ QuickSortRec.qsortBody (fun τ => QsDone a0 (τ.glob.arrs "a") l u) σ := by
  unfold QuickSortRec.qsortBody
  rw [wp_ite]
  simp only [evalBExpr, evalExpr, hlo, hhi, IntCmpOp.apply]
  by_cases hc : (l : Int) < (u : Int) - 1
  · simp only [hc, decide_true]
    have hhb : (u - 1 : Nat) < a0.length := by omega
    simp only [wp_seq, wp_lassign]
    have h1u : (1 : Int) ≤ u := by omega
    simp [hhi, hA, hlo, h1u, List.getElem?_eq_getElem hhb]
    have eHI : ((u : Int) - 1).toNat = u - 1 := by omega
    refine qs_inner (a0 := a0) (N := a0.length) (LO := l) (HI := (u : Int) - 1)
      (PIV := a0[u - 1]) hA rfl (by omega) hc (by omega) (by simp [hhi]) (by simp)
      (by simp [eHI]) (by simp) (by simp) ?_
    intro τ hlo2 hhi2 hal2 hP2 ht2 hd2 hs12 hs22 hH2 hL2 hR2
    simp only [eHI, Int.toNat_natCast, show u - 1 + 1 = u by omega] at ht2 hd2 hH2
    simp only [upd] at hlo2
    simp at hlo2
    rw [hlo] at hlo2
    obtain ⟨P, hPs⟩ : ∃ P : Nat, τ.loc "s" + 1 = P := ⟨(τ.loc "s" + 1).toNat, by omega⟩
    have hPb : P < (τ.glob.arrs "a").length := by omega
    have hhb' : u - 1 < (τ.glob.arrs "a").length := by omega
    simp only [wp_seq, wp_lassign, wp_store]
    simp [hPs, hhi2, List.getElem?_eq_getElem hPb, eHI, List.getElem?_eq_getElem hhb', h1u]
    refine ⟨hPb, hhb', ?_⟩
    have hs : τ.loc "s" = (P : Int) - 1 := by omega
    have hvP : (((τ.glob.arrs "a").set P (τ.glob.arrs "a")[u - 1]).set (u - 1)
        (τ.glob.arrs "a")[P])[P]'(by simp; omega) = a0[u - 1] := by
      rw [List.getElem_set]
      split
      · rename_i h; subst h; exact hH2 hhb'
      · rw [List.getElem_set_self]; exact hH2 hhb'
    refine wp_qcall (l := l) (u := P) (by simp [evalArgs, hlo2, hs]) (by omega)
      (by simp; omega) ?_
    intro γ2 h2
    refine wp_qcall (l := P + 1) (u := u) (by simp [evalArgs, hhi2, hs]; omega) (by omega)
      (by have := h2.1; simp at this ⊢; omega) ?_
    intro γ3 h3
    simp only [upd, ite_true] at h2
    refine qs_combine (a1 := ((τ.glob.arrs "a").set P (τ.glob.arrs "a")[u - 1]).set (u - 1)
        (τ.glob.arrs "a")[P]) (PIV := a0[u - 1]) (P := P) (by omega) (by omega) hu
      (by simp [hal2]) ((List.set_set_perm hPb hhb').trans hP2) ?_ ?_ (fun _ => hvP) ?_ ?_ h2 h3
    · rw [List.take_set_of_le (by omega), List.take_set_of_le (by omega)]; exact ht2
    · rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]; exact hd2
    · intro x hx h1 h2
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
      exact hL2 x (by omega) (by omega) (by omega)
    · intro y hy h1 h2
      rw [List.getElem_set]
      split
      · exact Int.le_of_lt (hR2 P hPb (by omega) (by omega))
      · rw [List.getElem_set_ne (by omega)]
        exact Int.le_of_lt (hR2 y (by omega) (by omega) (by omega))
  · simp only [hc, decide_false, wp_skip]
    subst hA
    exact ⟨rfl, List.Perm.refl _, rfl, rfl, fun i j hij hj hi hju => by omega⟩


theorem qs_procWp : ∀ p s, specOf qsSpecs p = some s → LHL.WP.ProcWp QΓ s QF p := by
  intro p s hs
  simp only [qsSpecs, specOf] at hs
  split at hs
  · next hp =>
    cases hs; subst hp
    refine ⟨_, rfl, ?_⟩
    rintro ⟨γ, vs⟩ - ⟨l, u, hvs, hlu, hu⟩
    simp only at hvs hu
    subst hvs
    refine LHL.WP.WpD.ok_conseq (qsort_body (a0 := γ.arrs "a") (l := l) (u := u) ?_ ?_ rfl hlu hu)
      ?_
    · simp [calleeEntry, assignParams]
    · simp [calleeEntry, assignParams]
    · intro τ hτ
      show qsPost _ _
      intro l' u' hvs'
      simp only [List.cons.injEq, and_true] at hvs'
      obtain ⟨e1, e2⟩ := hvs'
      have : l' = l := by omega
      have : u' = u := by omega
      subst l' u'
      exact hτ
  · cases hs

theorem quickSortRec_ok : LHL.WP.ProgramProvable QuickSortRec.spec QuickSortRec.program := by
  refine LHL.WP.programProvable_of_specs qs_procWp ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, contents, rfl, -⟩ := hentry
  simp only [QuickSortRec.spec, QuickSortRec.LenIs, State.gv, State.arr] at hpre
  obtain ⟨hn0, hal⟩ := hpre
  obtain ⟨N, hN⟩ : ∃ N : Nat, gv "n" = N := ⟨(gv "n").toNat, by omega⟩
  rw [hN] at hal
  simp only [Int.toNat_natCast] at hal
  refine LHL.WP.WpD.ok_conseq (P := fun τ => QsDone (contents "a") (τ.glob.arrs "a") 0 N)
    (wp_qcall (l := 0) (u := N) (by simp [evalArgs, hN]) (by omega) (by simp [hal])
      fun γ' h => h) ?_
  rintro τ ⟨-, hP, -, -, hS⟩
  show QuickSortRec.Sorted (τ.glob.arrs "a") ∧ (τ.glob.arrs "a").Perm (contents "a")
  refine ⟨?_, hP⟩
  unfold QuickSortRec.Sorted
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact hS i j hij hj (by omega) (by have := hP.length_eq; omega)

-- !task @end

end LHL.Task
