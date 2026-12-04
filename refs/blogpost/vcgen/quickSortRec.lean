/-
  Reference (vcgen): `qsort` gets a contract (`qsSpec`: called on `[lo, hi]`
  inside the array, it sorts `a[lo..hi]` in place, `QsDone`), the partition
  loop an invariant (`partInv`) and its `WHEN` a cut (`partCut`); `main` only
  calls `qsort`.  The recursive calls are combined by `qs_combine`.
-/
open LHL.Vcgen LHL.Bench.Textbook.QuickSortRec

/-- `A'` is `A` with `A[lo..hi]` sorted in place. -/
def QsDone (A A' : List Int) (lo hi : Int) : Prop :=
  A'.length = A.length ∧ A'.Perm A ∧
  (∀ k : Nat, ((k : Int) < lo ∨ hi < k) → A'[k]?.getD 0 = A[k]?.getD 0) ∧
  ∀ i j : Nat, lo ≤ i → i < j → (j : Int) ≤ hi → A'[i]?.getD 0 ≤ A'[j]?.getD 0

def qsSpec : Contract :=
  .void (fun ((γ, args) : InitialState) => (0 : Int) ≤ args[0]?.getD 0 ∧ args[0]?.getD 0 ≤ args[1]?.getD 0 + 1 ∧
      args[1]?.getD 0 < ((γ.arrs "a").length : Int))
    (fun ((γ, args) : InitialState) γ' => QsDone (γ.arrs "a") (γ'.arrs "a") (args[0]?.getD 0) (args[1]?.getD 0))


theorem qs_refl {A : List Int} {lo hi : Int} (h : hi ≤ lo) : QsDone A A lo hi :=
  ⟨rfl, List.Perm.refl _, fun _ _ => rfl, fun i j h1 h2 h3 => by omega⟩

/-- A read of `a` after swapping cells `i` and `j` (both in bounds). -/
theorem qs_swap_getD {A : List Int} {i j : Nat} (hi : i < A.length) (hj : j < A.length) (k : Nat) :
    ((A.set i (A[j]?.getD 0)).set j (A[i]?.getD 0))[k]?.getD 0 =
      if k = j then A[i]?.getD 0 else if k = i then A[j]?.getD 0 else A[k]?.getD 0 := by
  rw [LHL.Lib.getD_set, LHL.Lib.getD_set]
  simp only [List.length_set]
  by_cases h1 : k = j
  · subst h1; rw [ite_eq_left ⟨rfl, hj⟩, ite_eq_left rfl]
  · rw [ite_eq_right (fun e => h1 e.1.symm), ite_eq_right h1]
    by_cases h2 : k = i
    · subst h2; rw [ite_eq_left ⟨rfl, hi⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun e => h2 e.1.symm), ite_eq_right h2]

/-- The middle of a permutation that fixes both ends is a permutation of the
    middle (`List`-level, `Nat` bounds `[l, u)`). -/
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

/-- Every cell of `[l, u]` after a sort in place holds a value that was in
    `[l, u]` before. -/
theorem qs_seg {A A' : List Int} {l u : Int} (h : QsDone A A' l u) (hl : 0 ≤ l)
    (hu : u < A.length) (k : Nat) (hk1 : l ≤ k) (hk2 : (k : Int) ≤ u) :
    ∃ x : Nat, l ≤ x ∧ (x : Int) ≤ u ∧ A'[k]?.getD 0 = A[x]?.getD 0 := by
  obtain ⟨hlen, hp, ho, -⟩ := h
  have ht : A'.take l.toNat = A.take l.toNat := by
    apply LHL.Lib.ext_getD (by simp [hlen])
    intro i _
    rw [LHL.Lib.getD_take, LHL.Lib.getD_take]
    split
    · exact ho i (Or.inl (by omega))
    · rfl
  have hd : A'.drop (u.toNat + 1) = A.drop (u.toNat + 1) := by
    apply LHL.Lib.ext_getD (by simp [hlen])
    intro i _
    rw [LHL.Lib.getD_drop, LHL.Lib.getD_drop]
    exact ho _ (Or.inr (by omega))
  obtain ⟨x, hx1, hx2, hx, hv⟩ := qs_seg_mem hlen ht hd hp (k := k) (by omega) (by omega) (by omega)
  refine ⟨x, by omega, by omega, ?_⟩
  rw [LHL.Lib.getD_eq_getElem (by omega), LHL.Lib.getD_eq_getElem hx, hv]

/-- The two recursive calls after the partition around `a1[s+1] = piv`. -/
theorem qs_combine {A0 A1 A2 A3 : List Int} {lo hi s piv : Int} (h0 : 0 ≤ lo)
    (hs1 : lo - 1 ≤ s) (hs2 : s < hi) (hhi : hi < A0.length)
    (h1l : A1.length = A0.length) (h1p : A1.Perm A0)
    (h1o : ∀ k : Nat, ((k : Int) < lo ∨ hi < k) → A1[k]?.getD 0 = A0[k]?.getD 0)
    (hP : A1[(s + 1).toNat]?.getD 0 = piv)
    (hL : ∀ x : Nat, lo ≤ x → (x : Int) ≤ s → A1[x]?.getD 0 ≤ piv)
    (hR : ∀ x : Nat, s + 1 < x → (x : Int) ≤ hi → piv ≤ A1[x]?.getD 0)
    (h2 : QsDone A1 A2 lo s) (h3 : QsDone A2 A3 (s + 2) hi) : QsDone A0 A3 lo hi := by
  have h2' := h2
  have h3' := h3
  obtain ⟨h2l, h2p, h2o, h2s⟩ := h2
  obtain ⟨h3l, h3p, h3o, h3s⟩ := h3
  refine ⟨by omega, h3p.trans (h2p.trans h1p), ?_, ?_⟩
  · intro k hk
    rw [h3o k (by omega), h2o k (by omega), h1o k hk]
  have vP : A3[(s + 1).toNat]?.getD 0 = piv := by
    rw [h3o _ (by omega), h2o _ (by omega), hP]
  have vL : ∀ k : Nat, lo ≤ k → (k : Int) ≤ s → A3[k]?.getD 0 ≤ piv := by
    intro k hk1 hk2
    rw [h3o k (by omega)]
    obtain ⟨x, hx1, hx2, hv⟩ := qs_seg h2' h0 (by omega) k hk1 hk2
    rw [hv]; exact hL x hx1 hx2
  have vR : ∀ k : Nat, s + 2 ≤ k → (k : Int) ≤ hi → piv ≤ A3[k]?.getD 0 := by
    intro k hk1 hk2
    obtain ⟨x, hx1, hx2, hv⟩ := qs_seg h3' (by omega) (by omega) k hk1 hk2
    rw [hv, h2o x (by omega)]; exact hR x (by omega) hx2
  intro i j hi hij hj
  by_cases hjs : (j : Int) ≤ s
  · rw [h3o i (by omega), h3o j (by omega)]
    exact h2s i j hi hij hjs
  by_cases his : s + 2 ≤ (i : Int)
  · exact h3s i j his hij hj
  have hi' : A3[i]?.getD 0 ≤ piv := by
    by_cases h : (i : Int) ≤ s
    · exact vL i hi h
    · obtain rfl : i = (s + 1).toNat := by omega
      exact Int.le_of_eq vP
  have hj' : piv ≤ A3[j]?.getD 0 := by
    by_cases h : s + 2 ≤ (j : Int)
    · exact vR j h hj
    · obtain rfl : j = (s + 1).toNat := by omega
      exact Int.le_of_eq vP.symm
  exact Int.le_trans hi' hj'

def partInv : Inv := fun σ₀ σ =>
  let A0 := σ₀.glob.arrs "a"
  let A := σ.glob.arrs "a"
  A.length = A0.length ∧ A.Perm A0 ∧
  (∀ k : Nat, ((k : Int) < σ.loc "lo" ∨ σ.loc "hi" ≤ k) → A[k]?.getD 0 = A0[k]?.getD 0) ∧
  σ.loc "lo" - 1 ≤ σ.loc "s" ∧ σ.loc "s" < σ.loc "q" ∧ σ.loc "q" ≤ σ.loc "hi" ∧
  (∀ x : Nat, σ.loc "lo" ≤ x → (x : Int) ≤ σ.loc "s" → A[x]?.getD 0 ≤ σ.loc "piv") ∧
  (∀ x : Nat, σ.loc "s" < x → (x : Int) < σ.loc "q" → σ.loc "piv" < A[x]?.getD 0)

def partCut : Inv := fun σ₀ σ =>
  let A0 := σ₀.glob.arrs "a"
  let A := σ.glob.arrs "a"
  A.length = A0.length ∧ A.Perm A0 ∧
  (∀ k : Nat, ((k : Int) < σ.loc "lo" ∨ σ.loc "hi" ≤ k) → A[k]?.getD 0 = A0[k]?.getD 0) ∧
  σ.loc "lo" - 1 ≤ σ.loc "s" ∧ σ.loc "s" ≤ σ.loc "q" ∧ σ.loc "q" < σ.loc "hi" ∧
  (∀ x : Nat, σ.loc "lo" ≤ x → (x : Int) ≤ σ.loc "s" → A[x]?.getD 0 ≤ σ.loc "piv") ∧
  (∀ x : Nat, σ.loc "s" < x → (x : Int) ≤ σ.loc "q" → σ.loc "piv" < A[x]?.getD 0)

def qsAnn : Annots := [("qsort", { spec := qsSpec, invs := [partInv], cuts := [none, some partCut] })]

theorem qs_procs : ProcsVC program qsAnn := by
  vc_gen [program, qsortBody, qsAnn, qsSpec, Contract.void, partInv, partCut]
  vc_intros
  vc_entry
  vc_arith
  case c1.qsort.if2.cut.then => exact (LHL.Lib.swap_perm (by omega) (by omega)).trans inv1_2
  case c2.qsort.if2.cut.then =>
    rw [qs_swap_getD (by omega) (by omega)]
    repeat' split
    all_goals first | omega | exact inv1_3 k h
  case c4.qsort.if2.cut.then =>
    rw [qs_swap_getD (by omega) (by omega)]
    split
    · rw [show (σw1.loc "s" + 1).toNat = (σw1.loc "q").toNat by omega]; exact cond2
    split
    · exact cond2
    · exact inv1_7 x h (by omega)
  case c5.qsort.if2.cut.then =>
    rw [qs_swap_getD (by omega) (by omega)]
    split
    · exact inv1_8 _ (by omega) (by omega)
    split
    · omega
    · exact inv1_8 x (by omega) (by omega)
  case c2.qsort.if2.cut.else =>
    by_cases hx : x = (σw1.loc "q").toNat
    · subst hx; exact cond2
    · exact inv1_8 x h (by omega)
  case c3.qsort.call2.pre =>
    have := callpost1.1
    simp only [List.length_set] at this
    omega
  case qsort.post.if1_else => exact qs_refl cond1
  case qsort.post.if1_then =>
    rcases e with σ1 | ⟨_ | v, σ1⟩ <;> simp only at callpost1 <;>
      rcases e_1 with σ2 | ⟨_ | v2, σ2⟩ <;> simp only at callpost2 ⊢ <;>
      try exact callpost1.elim
    all_goals try exact callpost2.elim
    all_goals
      refine qs_combine (piv := (a.arrs "a")[(b[1]?.getD 0).toNat]?.getD 0) hpre inv1_4
        (by omega) hpre_2 (by simp [inv1_1])
        ((LHL.Lib.swap_perm (by omega) (by omega)).trans inv1_2) ?_ ?_ ?_ ?_ callpost1 callpost2
      · intro k hk
        rw [qs_swap_getD (by omega) (by omega)]
        repeat' split
        all_goals first | omega | exact inv1_3 k (hk.imp id Int.le_of_lt)
      · rw [qs_swap_getD (by omega) (by omega)]
        split
        · rw [show (σw1.loc "s" + 1).toNat = (b[1]?.getD 0).toNat by omega]
          exact inv1_3 _ (Or.inr (by omega))
        split
        · exact inv1_3 _ (Or.inr (by omega))
        · omega
      · intro x h1 h2
        rw [qs_swap_getD (by omega) (by omega)]
        split
        · omega
        split
        · omega
        · exact inv1_7 x h1 h2
      · intro x h1 h2
        rw [qs_swap_getD (by omega) (by omega)]
        split
        · exact Int.le_of_lt (inv1_8 _ (by omega) (by omega))
        split
        · omega
        · exact Int.le_of_lt (inv1_8 x (by omega) (by omega))

theorem qs_main : MainVC program qsAnn spec [] := by
  vc_gen [program, mainBody, qsAnn, qsSpec, Contract.void, spec, LenIs, Sorted]
  vc_intros
  vc_entry
  vc_arith
  case c1.post =>
    rw [LHL.Lib.pairwise_iff_getD]
    intro i j hij hj
    have := callpost1.1
    exact callpost1.2.2.2 i j (by omega) hij (by omega)
  case c2.post => exact callpost1.2.1

theorem quickSortRec_ok :
    LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.QuickSortRec.spec LHL.Bench.Textbook.QuickSortRec.program :=
  ⟨_, _, _, qs_procs, qs_main⟩
