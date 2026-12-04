import LHL.WP.WPHelpers
import LHL.Bench.Textbook.MergeSortBU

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

/-! ### List lemmas for bottom-up mergesort -/

theorem ms_take_set_succ {L : List Int} {o : Nat} {z : Int} (h : o < L.length) :
    (L.set o z).take (o + 1) = L.take o ++ [z] := by
  induction L generalizing o with
  | nil => simp at h
  | cons x t ih =>
    cases o with
    | zero => simp
    | succ o => simp at h; simp [ih (by omega)]

theorem ms_take_succ {L : List Int} {i : Nat} (h : i < L.length) :
    L.take (i + 1) = L.take i ++ [L[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

/-- The slice `L[i..j)`. -/
def msSlc (L : List Int) (i j : Nat) : List Int := (L.take j).drop i

theorem msSlc_nil {L : List Int} {i j : Nat} (h : j ≤ i) : msSlc L i j = [] := by
  simp [msSlc]; omega

theorem msSlc_cons {L : List Int} {i j : Nat} (hij : i < j) (hj : j ≤ L.length) :
    msSlc L i j = L[i]'(by omega) :: msSlc L (i + 1) j := by
  unfold msSlc
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

abbrev msLe : Int → Int → Bool := fun a b => decide (a ≤ b)

open LHL.Bench.Textbook.MergeSortBU in
theorem ms_sorted_merge {X Y : List Int} (hX : Sorted X) (hY : Sorted Y) :
    Sorted (List.merge X Y msLe) := by
  have h := List.pairwise_merge (le := msLe)
    (by intro a b c hab hbc; simp at hab hbc ⊢; omega)
    (by intro a b; simp; omega) X Y
    (List.Pairwise.imp (by intro a b h; simpa using h) hX)
    (List.Pairwise.imp (by intro a b h; simpa using h) hY)
  exact List.Pairwise.imp (by intro a b h; simpa using h) h

/-- Every `W`-aligned block of width `W` is sorted. -/
def MsBlocked (W : Nat) (xs : List Int) : Prop :=
  ∀ k, LHL.Bench.Textbook.MergeSortBU.Sorted ((xs.drop (k * W)).take W)

theorem msBlocked_one (xs : List Int) : MsBlocked 1 xs := by
  intro k
  cases h : xs.drop (k * 1) with
  | nil => simp [LHL.Bench.Textbook.MergeSortBU.Sorted]
  | cons x t => simp [LHL.Bench.Textbook.MergeSortBU.Sorted]

theorem msBlocked_sorted {W : Nat} {xs : List Int} (h : MsBlocked W xs) (hle : xs.length ≤ W) :
    LHL.Bench.Textbook.MergeSortBU.Sorted xs := by
  have := h 0
  simpa [List.take_of_length_le hle] using this

theorem msBlocked_nil (W : Nat) : MsBlocked W [] := by
  intro k; simp [LHL.Bench.Textbook.MergeSortBU.Sorted]

theorem msBlocked_append {W k : Nat} {X M : List Int} (hX : MsBlocked W X) (hlen : X.length = k * W)
    (hM : LHL.Bench.Textbook.MergeSortBU.Sorted M) (hMl : M.length ≤ W) : MsBlocked W (X ++ M) := by
  intro j
  rcases Nat.lt_or_ge j k with hj | hj
  · have hle : j * W + W ≤ X.length := by
      rw [hlen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
    exact hX j
  · rcases Nat.lt_or_ge k j with hj' | hj'
    · have hle : X.length + W ≤ j * W := by
        rw [hlen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj'
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp [LHL.Bench.Textbook.MergeSortBU.Sorted]
    · have : j = k := by omega
      subst this
      rw [← hlen, List.drop_left, List.take_of_length_le hMl]
      exact hM

/-- The two half-blocks of the `k`-th `2W`-chunk are blocks `2k` and `2k+1`. -/
theorem msBlocked_left {W k N : Nat} {A : List Int} (hA : MsBlocked W A) (hl : A.length = N) :
    LHL.Bench.Textbook.MergeSortBU.Sorted (msSlc A (k * (2 * W)) (min (k * (2 * W) + W) N)) := by
  have h := hA (2 * k)
  unfold msSlc
  rw [List.drop_take]
  have e : 2 * k * W = k * (2 * W) := by rw [Nat.mul_comm 2 k, Nat.mul_assoc]
  rw [e] at h
  have : (A.drop (k * (2 * W))).take (min (k * (2 * W) + W) N - k * (2 * W))
      = (A.drop (k * (2 * W))).take W := by
    rw [List.take_eq_take_iff]; simp; omega
  rw [this]; exact h

theorem msBlocked_right {W k N : Nat} {A : List Int} (hA : MsBlocked W A) (hl : A.length = N) :
    LHL.Bench.Textbook.MergeSortBU.Sorted
      (msSlc A (min (k * (2 * W) + W) N) (min (k * (2 * W) + 2 * W) N)) := by
  by_cases hm : k * (2 * W) + W ≤ N
  · have h := hA (2 * k + 1)
    unfold msSlc
    rw [List.drop_take]
    have e : (2 * k + 1) * W = k * (2 * W) + W := by
      rw [Nat.succ_mul, Nat.mul_comm 2 k, Nat.mul_assoc]
    rw [e] at h
    have e2 : min (k * (2 * W) + W) N = k * (2 * W) + W := by omega
    rw [e2]
    have : (A.drop (k * (2 * W) + W)).take (min (k * (2 * W) + 2 * W) N - (k * (2 * W) + W))
        = (A.drop (k * (2 * W) + W)).take W := by
      rw [List.take_eq_take_iff]; simp; omega
    rw [this]; exact h
  · rw [msSlc_nil (by omega)]
    simp [LHL.Bench.Textbook.MergeSortBU.Sorted]

theorem ms_take_slc {A : List Int} {lo hi : Nat} (h : lo ≤ hi) :
    A.take lo ++ msSlc A lo hi = A.take hi := by
  unfold msSlc
  have : A.take lo = (A.take hi).take lo := by rw [List.take_take]; congr 1; omega
  rw [this, List.take_append_drop]

theorem ms_slc_app {A : List Int} {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    msSlc A lo mid ++ msSlc A mid hi = msSlc A lo hi := by
  have e1 := ms_take_slc (A := A) h1
  have e2 := ms_take_slc (A := A) h2
  have e3 := ms_take_slc (A := A) (Nat.le_trans h1 h2)
  rw [← e2, ← e1, List.append_assoc] at e3
  exact (List.append_cancel_left e3).symm


theorem ms_merge_left {A : List Int} {u mid v hi : Nat} (hu : u < mid) (hm : mid ≤ A.length)
    (hh : hi ≤ A.length) (hc : hi ≤ v ∨ ∃ hv : v < hi, A[u]'(by omega) ≤ A[v]'(by omega)) :
    List.merge (msSlc A u mid) (msSlc A v hi) msLe
      = A[u]'(by omega) :: List.merge (msSlc A (u + 1) mid) (msSlc A v hi) msLe := by
  rcases hc with hc | ⟨hv, hc⟩
  · rw [msSlc_nil (L := A) (i := v) hc, List.merge_right, List.merge_right, msSlc_cons hu hm]
  · rw [msSlc_cons (L := A) (i := v) hv hh, msSlc_cons hu hm, List.cons_merge_cons]
    simp [hc]

theorem ms_merge_right {A : List Int} {u mid v hi : Nat} (hv : v < hi) (hm : mid ≤ A.length)
    (hh : hi ≤ A.length) (hc : mid ≤ u ∨ ∃ hu : u < mid, ¬ A[u]'(by omega) ≤ A[v]'(by omega)) :
    List.merge (msSlc A u mid) (msSlc A v hi) msLe
      = A[v]'(by omega) :: List.merge (msSlc A u mid) (msSlc A (v + 1) hi) msLe := by
  rcases hc with hc | ⟨hu, hc⟩
  · rw [msSlc_nil (L := A) (i := u) hc, List.nil_merge, List.nil_merge, msSlc_cons hv hh]
  · rw [msSlc_cons (L := A) (i := v) hv hh, msSlc_cons hu hm, List.cons_merge_cons]
    simp [hc]

def msMrgLoop : Cmd :=
  WHILE (V "u" <? V "mid" ||? V "v" <? V "hi") (
        IF (V "hi" <=? V "v" ||? V "u" <? V "mid" &&? A "a" (V "u") <=? A "a" (V "v")) (
          "buf"⟦V "o"⟧ ::= A "a" (V "u") ;;
          "u" ::= V "u" + 1) (
          "buf"⟦V "o"⟧ ::= A "a" (V "v") ;;
          "v" ::= V "v" + 1) ;;
        "o" ::= V "o" + 1)

theorem ms_mrg_loop {F} {A Pre : List Int} {N : Nat} {LO MID HI : Int} {σ : State} {Q : State → Prop}
    (hA : σ.glob.arrs "a" = A) (hAl : A.length = N)
    (hbl : (σ.glob.arrs "buf").length = N) (hpre : (σ.glob.arrs "buf").take LO.toNat = Pre)
    (h0 : 0 ≤ LO) (h1 : LO ≤ MID) (h2 : MID ≤ HI) (h3 : HI ≤ N)
    (hu : σ.loc "u" = LO) (hv : σ.loc "v" = MID) (ho : σ.loc "o" = LO) (hm : σ.loc "mid" = MID)
    (hh : σ.loc "hi" = HI)
    (hQ : ∀ σ', σ'.glob.vars = σ.glob.vars → σ'.glob.arrs "a" = A → (σ'.glob.arrs "buf").length = N →
      (σ'.glob.arrs "buf").take HI.toNat
        = Pre ++ List.merge (msSlc A LO.toNat MID.toNat) (msSlc A MID.toNat HI.toNat) msLe →
      σ'.loc "lo" = σ.loc "lo" → σ'.loc "w" = σ.loc "w" → Q σ') :
    Wp F msMrgLoop Q σ := by
  refine wp_while (fun τ => τ.glob.vars = σ.glob.vars ∧ τ.glob.arrs "a" = A ∧
      (τ.glob.arrs "buf").length = N ∧
      τ.loc "lo" = σ.loc "lo" ∧ τ.loc "w" = σ.loc "w" ∧ τ.loc "mid" = MID ∧ τ.loc "hi" = HI ∧
      LO ≤ τ.loc "u" ∧ τ.loc "u" ≤ MID ∧ MID ≤ τ.loc "v" ∧ τ.loc "v" ≤ HI ∧
      τ.loc "o" = τ.loc "u" + τ.loc "v" - MID ∧
      ∃ P, (τ.glob.arrs "buf").take (τ.loc "o").toNat = Pre ++ P ∧
        P ++ List.merge (msSlc A (τ.loc "u").toNat MID.toNat) (msSlc A (τ.loc "v").toNat HI.toNat) msLe
          = List.merge (msSlc A LO.toNat MID.toNat) (msSlc A MID.toNat HI.toNat) msLe)
    ⟨rfl, hA, hbl, rfl, rfl, hm, hh, by omega, by omega, by omega, by omega, by omega, [],
      by rw [ho, hpre]; simp, by rw [hu, hv]; simp⟩ ?_
  rintro τ ⟨hg, ha, hbl', hlo, hw, hm', hh', hu1, hu2, hv1, hv2, ho', P, hP1, hP2⟩
  have hN : MID.toNat ≤ A.length ∧ HI.toNat ≤ A.length := by omega
  have hL : ∀ hut : (τ.loc "u").toNat < MID.toNat,
      List.merge (msSlc A (τ.loc "u").toNat MID.toNat) (msSlc A (τ.loc "v").toNat HI.toNat) msLe
        = A[(τ.loc "u").toNat]'(by omega) ::
          List.merge (msSlc A ((τ.loc "u").toNat + 1) MID.toNat) (msSlc A (τ.loc "v").toNat HI.toNat) msLe →
      Wp F ("buf"⟦V "o"⟧ ::= LHL.A "a" (V "u") ;; "u" ::= V "u" + 1)
        (Wp F ("o" ::= V "o" + 1) (fun τ => τ.glob.vars = σ.glob.vars ∧ τ.glob.arrs "a" = A ∧
      (τ.glob.arrs "buf").length = N ∧
      τ.loc "lo" = σ.loc "lo" ∧ τ.loc "w" = σ.loc "w" ∧ τ.loc "mid" = MID ∧ τ.loc "hi" = HI ∧
      LO ≤ τ.loc "u" ∧ τ.loc "u" ≤ MID ∧ MID ≤ τ.loc "v" ∧ τ.loc "v" ≤ HI ∧
      τ.loc "o" = τ.loc "u" + τ.loc "v" - MID ∧
      ∃ P, (τ.glob.arrs "buf").take (τ.loc "o").toNat = Pre ++ P ∧
        P ++ List.merge (msSlc A (τ.loc "u").toNat MID.toNat) (msSlc A (τ.loc "v").toNat HI.toNat) msLe
          = List.merge (msSlc A LO.toNat MID.toNat) (msSlc A MID.toNat HI.toNat) msLe)) τ := by
    intro hut hmerge
    have hu0 : 0 ≤ τ.loc "u" := by omega
    have hub : (τ.loc "u").toNat < A.length := by omega
    simp only [wp_seq, wp_store, wp_lassign]
    simp [ha, hu0, List.getElem?_eq_getElem hub]
    refine ⟨by omega, by omega, hg, hbl', hlo, hw, hm', hh', by omega, by omega, hv1, hv2, by omega,
      P ++ [A[(τ.loc "u").toNat]], ?_, ?_⟩
    · rw [show (τ.loc "o" + 1).toNat = (τ.loc "o").toNat + 1 by omega, ms_take_set_succ (by omega), hP1]
      simp
    · rw [show (τ.loc "u" + 1).toNat = (τ.loc "u").toNat + 1 by omega, ← hP2, hmerge]
      simp
  have hR : ∀ hvt : (τ.loc "v").toNat < HI.toNat,
      List.merge (msSlc A (τ.loc "u").toNat MID.toNat) (msSlc A (τ.loc "v").toNat HI.toNat) msLe
        = A[(τ.loc "v").toNat]'(by omega) ::
          List.merge (msSlc A (τ.loc "u").toNat MID.toNat) (msSlc A ((τ.loc "v").toNat + 1) HI.toNat) msLe →
      Wp F ("buf"⟦V "o"⟧ ::= LHL.A "a" (V "v") ;; "v" ::= V "v" + 1)
        (Wp F ("o" ::= V "o" + 1) (fun τ => τ.glob.vars = σ.glob.vars ∧ τ.glob.arrs "a" = A ∧
      (τ.glob.arrs "buf").length = N ∧
      τ.loc "lo" = σ.loc "lo" ∧ τ.loc "w" = σ.loc "w" ∧ τ.loc "mid" = MID ∧ τ.loc "hi" = HI ∧
      LO ≤ τ.loc "u" ∧ τ.loc "u" ≤ MID ∧ MID ≤ τ.loc "v" ∧ τ.loc "v" ≤ HI ∧
      τ.loc "o" = τ.loc "u" + τ.loc "v" - MID ∧
      ∃ P, (τ.glob.arrs "buf").take (τ.loc "o").toNat = Pre ++ P ∧
        P ++ List.merge (msSlc A (τ.loc "u").toNat MID.toNat) (msSlc A (τ.loc "v").toNat HI.toNat) msLe
          = List.merge (msSlc A LO.toNat MID.toNat) (msSlc A MID.toNat HI.toNat) msLe)) τ := by
    intro hvt hmerge
    have hv0 : 0 ≤ τ.loc "v" := by omega
    have hvb : (τ.loc "v").toNat < A.length := by omega
    simp only [wp_seq, wp_store, wp_lassign]
    simp [ha, hv0, List.getElem?_eq_getElem hvb]
    refine ⟨by omega, by omega, hg, hbl', hlo, hw, hm', hh', hu1, hu2, by omega, by omega, by omega,
      P ++ [A[(τ.loc "v").toNat]], ?_, ?_⟩
    · rw [show (τ.loc "o" + 1).toNat = (τ.loc "o").toNat + 1 by omega, ms_take_set_succ (by omega), hP1]
      simp
    · rw [show (τ.loc "v" + 1).toNat = (τ.loc "v").toNat + 1 by omega, ← hP2, hmerge]
      simp
  simp only [evalBExpr, evalExpr, hm', hh', IntCmpOp.apply]
  have hu0 : 0 ≤ τ.loc "u" := by omega
  have hv0 : 0 ≤ τ.loc "v" := by omega
  by_cases hU : τ.loc "u" < MID
  · simp only [hU, decide_true]
    by_cases hHV : HI ≤ τ.loc "v"
    · have hc : evalBExpr (V "hi" <=? V "v" ||? V "u" <? V "mid" &&? LHL.A "a" (V "u") <=? LHL.A "a" (V "v")) τ
          = .ok true := by simp [hh', hHV]
      rw [wp_seq, wp_ite, hc]
      exact hL (by omega) (ms_merge_left (by omega) hN.1 hN.2 (Or.inl (by omega)))
    · have hub : (τ.loc "u").toNat < A.length := by omega
      have hvb : (τ.loc "v").toNat < A.length := by omega
      by_cases hle : A[(τ.loc "u").toNat] ≤ A[(τ.loc "v").toNat]
      · have hc : evalBExpr (V "hi" <=? V "v" ||? V "u" <? V "mid" &&? LHL.A "a" (V "u") <=? LHL.A "a" (V "v")) τ
            = .ok true := by
          simp [hh', hm', hHV, hU, ha, hu0, hv0, List.getElem?_eq_getElem hub, List.getElem?_eq_getElem hvb, hle]
        rw [wp_seq, wp_ite, hc]
        exact hL (by omega) (ms_merge_left (by omega) hN.1 hN.2 (Or.inr ⟨by omega, hle⟩))
      · have hc : evalBExpr (V "hi" <=? V "v" ||? V "u" <? V "mid" &&? LHL.A "a" (V "u") <=? LHL.A "a" (V "v")) τ
            = .ok false := by
          simp [hh', hm', hHV, hU, ha, hu0, hv0, List.getElem?_eq_getElem hub, List.getElem?_eq_getElem hvb, hle]
        rw [wp_seq, wp_ite, hc]
        exact hR (by omega) (ms_merge_right (by omega) hN.1 hN.2 (Or.inr ⟨by omega, hle⟩))
  · by_cases hV : τ.loc "v" < HI
    · simp only [hU, hV, decide_true, decide_false]
      have hc : evalBExpr (V "hi" <=? V "v" ||? V "u" <? V "mid" &&? LHL.A "a" (V "u") <=? LHL.A "a" (V "v")) τ
          = .ok false := by simp [hh', hm', hU, show ¬ HI ≤ τ.loc "v" by omega]
      rw [wp_seq, wp_ite, hc]
      exact hR (by omega) (ms_merge_right (by omega) hN.1 hN.2 (Or.inl (by omega)))
    · simp only [hU, hV, decide_false]
      refine hQ τ hg ha hbl' ?_ hlo hw
      have e1 : (τ.loc "u").toNat = MID.toNat := by omega
      have e2 : (τ.loc "v").toNat = HI.toNat := by omega
      rw [e1, e2, msSlc_nil (Nat.le_refl _), msSlc_nil (Nat.le_refl _), List.nil_merge, List.append_nil] at hP2
      rw [show (τ.loc "o").toNat = HI.toNat by omega] at hP1
      rw [hP1, hP2]

theorem ms_slc_length {A : List Int} {N i j : Nat} (hA : A.length = N) (hij : i ≤ j) (hj : j ≤ N) :
    (msSlc A i j).length = j - i := by
  simp [msSlc, hA]; omega

theorem ms_pass_step {A X : List Int} {N W k : Nat} (hAl : A.length = N) (hB : MsBlocked W A)
    (hk : k * (2 * W) ≤ N) (hX : MsBlocked (2 * W) X) (hXl : X.length = k * (2 * W))
    (hXp : X.Perm (A.take (k * (2 * W)))) :
    MsBlocked (2 * W) (X ++ List.merge (msSlc A (k * (2 * W)) (min (k * (2 * W) + W) N))
        (msSlc A (min (k * (2 * W) + W) N) (min (k * (2 * W) + 2 * W) N)) msLe) ∧
      (X ++ List.merge (msSlc A (k * (2 * W)) (min (k * (2 * W) + W) N))
        (msSlc A (min (k * (2 * W) + W) N) (min (k * (2 * W) + 2 * W) N)) msLe).Perm
        (A.take (min (k * (2 * W) + 2 * W) N)) := by
  have hl : (List.merge (msSlc A (k * (2 * W)) (min (k * (2 * W) + W) N))
        (msSlc A (min (k * (2 * W) + W) N) (min (k * (2 * W) + 2 * W) N)) msLe).length ≤ 2 * W := by
    rw [List.length_merge, ms_slc_length hAl (by omega) (by omega), ms_slc_length hAl (by omega) (by omega)]
    omega
  refine ⟨msBlocked_append hX hXl (ms_sorted_merge (msBlocked_left hB hAl) (msBlocked_right hB hAl)) hl, ?_⟩
  refine (List.Perm.append hXp (List.merge_perm_append _)).trans ?_
  rw [ms_slc_app (by omega) (by omega), ms_take_slc (by omega)]

def msLoInv (g : GVar → Int) (A : List Int) (N W : Nat) (τ : State) : Prop :=
  τ.glob.vars = g ∧ τ.glob.arrs "a" = A ∧ (τ.glob.arrs "buf").length = N ∧ τ.loc "w" = (W : Int) ∧
    ∃ k : Nat, τ.loc "lo" = ((k * (2 * W) : Nat) : Int) ∧
      MsBlocked (2 * W) ((τ.glob.arrs "buf").take (k * (2 * W))) ∧
      ((τ.glob.arrs "buf").take (k * (2 * W))).Perm (A.take (k * (2 * W)))

def msLoTail : Cmd := msMrgLoop ;; "lo" ::= V "lo" + 2 * V "w"

theorem ms_lo_tail {F} {A : List Int} {N W k : Nat} {g : GVar → Int} {τ : State}
    (hA : τ.glob.arrs "a" = A) (hAl : A.length = N) (hg : τ.glob.vars = g)
    (hbl : (τ.glob.arrs "buf").length = N) (hw : τ.loc "w" = (W : Int)) (hB : MsBlocked W A)
    (hlo : τ.loc "lo" = ((k * (2 * W) : Nat) : Int)) (hlt : k * (2 * W) < N)
    (hkB : MsBlocked (2 * W) ((τ.glob.arrs "buf").take (k * (2 * W))))
    (hkP : ((τ.glob.arrs "buf").take (k * (2 * W))).Perm (A.take (k * (2 * W))))
    (hmid : τ.loc "mid" = min (((k * (2 * W) : Nat) : Int) + W) N)
    (hhi : τ.loc "hi" = min (((k * (2 * W) : Nat) : Int) + 2 * W) N)
    (hu : τ.loc "u" = ((k * (2 * W) : Nat) : Int))
    (hv : τ.loc "v" = min (((k * (2 * W) : Nat) : Int) + W) N)
    (ho : τ.loc "o" = ((k * (2 * W) : Nat) : Int)) :
    Wp F msLoTail (msLoInv g A N W) τ := by
  rw [msLoTail, wp_seq]
  refine ms_mrg_loop (Pre := (τ.glob.arrs "buf").take (k * (2 * W))) hA hAl hbl (by congr 1) (by omega)
    (by omega) (by omega) (by omega) hu hv ho hmid hhi ?_
  intro σ' hg' ha' hbl' htake hlo' hw'
  have c1 : (((k * (2 * W) : Nat) : Int)).toNat = k * (2 * W) := by omega
  have c2 : (min (((k * (2 * W) : Nat) : Int) + W) N).toNat = min (k * (2 * W) + W) N := by omega
  have c3 : (min (((k * (2 * W) : Nat) : Int) + 2 * W) N).toNat = min (k * (2 * W) + 2 * W) N := by
    omega
  rw [c1, c2, c3] at htake
  obtain ⟨hB', hP'⟩ := ms_pass_step hAl hB (by omega) hkB (by simp; omega) hkP
  rw [← htake] at hB' hP'
  have e1 : (σ'.glob.arrs "buf").take ((k + 1) * (2 * W))
      = (σ'.glob.arrs "buf").take (min (k * (2 * W) + 2 * W) N) := by
    rw [List.take_eq_take_iff, Nat.succ_mul]; omega
  have e2 : A.take ((k + 1) * (2 * W)) = A.take (min (k * (2 * W) + 2 * W) N) := by
    rw [List.take_eq_take_iff, Nat.succ_mul]; omega
  rw [wp_lassign]
  simp only [evalExpr, hlo', hw', hlo, hw, IntBinOp.apply]
  refine ⟨hg'.trans hg, ha', hbl', by simp [hw', hw], k + 1, ?_, by rw [← e1] at hB'; exact hB',
    by rw [← e1, ← e2] at hP'; exact hP'⟩
  simp [Int.add_mul]

def msLoLoop : Cmd :=
    WHILE (V "lo" <? G "n") (
      "mid" ::= V "lo" + V "w" ;;
      WHEN (G "n" <? V "mid") ("mid" ::= G "n") ;;
      "hi" ::= V "lo" + 2 * V "w" ;;
      WHEN (G "n" <? V "hi") ("hi" ::= G "n") ;;
      "u" ::= V "lo" ;;
      "v" ::= V "mid" ;;
      "o" ::= V "lo" ;;
      msLoTail)

theorem ms_lo_loop {F} {A : List Int} {N W : Nat} {σ : State} {Q : State → Prop}
    (hA : σ.glob.arrs "a" = A) (hAl : A.length = N) (hn : σ.glob.vars "n" = N)
    (hbl : (σ.glob.arrs "buf").length = N)
    (hw : σ.loc "w" = W) (hW : 0 < W) (hlo : σ.loc "lo" = 0) (hB : MsBlocked W A)
    (hQ : ∀ σ', σ'.glob.vars = σ.glob.vars → σ'.glob.arrs "a" = A → (σ'.glob.arrs "buf").length = N →
      σ'.loc "w" = (W : Int) → MsBlocked (2 * W) (σ'.glob.arrs "buf") → (σ'.glob.arrs "buf").Perm A → Q σ') :
    Wp F msLoLoop Q σ := by
  refine wp_while (msLoInv σ.glob.vars A N W)
    ⟨rfl, hA, hbl, hw, 0, by simp [hlo], by simp [msBlocked_nil], by simp⟩ ?_
  rintro τ ⟨hg, ha, hbl', hw', k, hk, hkB, hkP⟩
  simp only [evalBExpr, evalExpr, hg, hn, hk, IntCmpOp.apply]
  by_cases hlt : ((k * (2 * W) : Nat) : Int) < (N : Int)
  · simp only [hlt, decide_true]
    simp only [wp_seq, wp_lassign, wp_ite, wp_skip]
    by_cases h1 : (N : Int) < (k : Int) * (2 * W) + W <;>
      by_cases h2 : (N : Int) < (k : Int) * (2 * W) + 2 * W <;>
      simp [hg, hn, hk, hw', h1, h2] <;>
      refine ms_lo_tail (k := k) (by simpa using ha) hAl (by simpa using hg) (by simpa using hbl')
        (by simpa using hw') hB (by simpa using hk) (by omega) (by simpa using hkB) (by simpa using hkP)
        ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega
  · simp only [hlt, decide_false]
    have e1 : (τ.glob.arrs "buf").take (k * (2 * W)) = τ.glob.arrs "buf" :=
      List.take_of_length_le (by omega)
    have e2 : A.take (k * (2 * W)) = A := List.take_of_length_le (by omega)
    rw [e1] at hkB hkP; rw [e2] at hkP
    exact hQ τ hg ha hbl' hw' hkB hkP

def msCpLoop : Cmd :=
  WHILE (V "i" <? G "n") (
    "a"⟦V "i"⟧ ::= LHL.A "buf" (V "i") ;;
    "i" ::= V "i" + 1)

theorem ms_cp_loop {F} {B : List Int} {N : Nat} {σ : State} {Q : State → Prop}
    (hB : σ.glob.arrs "buf" = B) (hBl : B.length = N) (hal : (σ.glob.arrs "a").length = N)
    (hn : σ.glob.vars "n" = N) (hi : σ.loc "i" = 0)
    (hQ : ∀ σ', σ'.glob.vars = σ.glob.vars → σ'.glob.arrs "a" = B → σ'.glob.arrs "buf" = B →
      σ'.loc "w" = σ.loc "w" → Q σ') :
    Wp F msCpLoop Q σ := by
  refine wp_while (fun τ => τ.glob.vars = σ.glob.vars ∧ τ.glob.arrs "buf" = B ∧
      (τ.glob.arrs "a").length = N ∧ τ.loc "w" = σ.loc "w" ∧ 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ N ∧
      (τ.glob.arrs "a").take (τ.loc "i").toNat = B.take (τ.loc "i").toNat)
    ⟨rfl, hB, hal, rfl, by omega, by omega, by simp [hi]⟩ ?_
  rintro τ ⟨hg, hb, hal', hw, hi0, hiN, htk⟩
  simp only [evalBExpr, evalExpr, hg, hn, IntCmpOp.apply]
  by_cases hlt : τ.loc "i" < N
  · simp only [hlt, decide_true]
    have hib : (τ.loc "i").toNat < B.length := by omega
    simp only [wp_seq, wp_store, wp_lassign]
    simp [hb, hi0, List.getElem?_eq_getElem hib]
    refine ⟨by omega, hg, hal', hw, by omega, by omega, ?_⟩
    rw [show (τ.loc "i" + 1).toNat = (τ.loc "i").toNat + 1 by omega, ms_take_set_succ (by omega), htk,
      ms_take_succ hib]
  · simp only [hlt, decide_false]
    refine hQ τ hg ?_ hb hw
    have e : (τ.loc "i").toNat = N := by omega
    rw [e, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htk
    exact htk

open LHL.Bench.Textbook.MergeSortBU in
theorem mergeSortBU_ok : LHL.WP.ProgramProvable LHL.Bench.Textbook.MergeSortBU.spec LHL.Bench.Textbook.MergeSortBU.program := by
  refine provable_of_wp rfl fun σ₀ hentry hpre => ?_
  obtain ⟨gv, contents, rfl, -⟩ := hentry
  simp only [spec, LenIs, State.gv, State.arr] at hpre ⊢
  obtain ⟨⟨hn0, hal⟩, -, hbl⟩ := hpre
  obtain ⟨N, hN⟩ : ∃ N : Nat, gv "n" = N := ⟨(gv "n").toNat, by omega⟩
  rw [hN] at hal hbl
  simp only [Int.toNat_natCast] at hal hbl
  simp only [mainBody, wp_seq, wp_lassign]
  simp only [evalExpr]
  refine wp_while (fun τ => τ.glob.vars = gv ∧ (τ.glob.arrs "a").length = N ∧
      (τ.glob.arrs "buf").length = N ∧ (τ.glob.arrs "a").Perm (contents "a") ∧
      ∃ W : Nat, 0 < W ∧ τ.loc "w" = W ∧ MsBlocked W (τ.glob.arrs "a"))
    ⟨rfl, hal, hbl, List.Perm.refl _, 1, by omega, by simp, msBlocked_one _⟩ ?_
  rintro τ ⟨hg, hal', hbl', hP, W, hW, hw, hB⟩
  simp only [evalBExpr, evalExpr, hg, hN, hw, IntCmpOp.apply]
  by_cases hlt : (W : Int) < N
  · simp only [hlt, decide_true]
    rw [wp_seq, wp_lassign]
    simp only [evalExpr]
    rw [wp_seq]
    refine ms_lo_loop (A := τ.glob.arrs "a") rfl hal' ?_ hbl' ?_ hW ?_ hB ?_
    · simp [hg, hN]
    · simp [hw]
    · simp
    intro σ' hg' ha' hbl'' hw' hB' hP'
    rw [wp_seq, wp_seq, wp_lassign]
    simp only [evalExpr]
    refine ms_cp_loop (B := σ'.glob.arrs "buf") rfl hbl'' ?_ ?_ ?_ ?_
    · simpa [ha'] using hal'
    · simp [hg', hg, hN]
    · simp
    intro σ'' hg'' ha'' hb'' hw''
    rw [wp_lassign]
    simp only [evalExpr, hw'', IntBinOp.apply]
    refine ⟨by simp [hg'', hg', hg], by simp [ha'', hbl''], by simp [hb'', hbl''], ?_, 2 * W, by omega,
      by simp [hw'], ?_⟩
    · show (σ''.glob.arrs "a").Perm _
      rw [ha'']; exact hP'.trans hP
    · show MsBlocked (2 * W) (σ''.glob.arrs "a")
      rw [ha'']; exact hB'
  · simp only [hlt, decide_false]
    simp only [Exit.state]
    exact ⟨msBlocked_sorted hB (by omega), hP⟩
-- !task @end

end LHL.Task
