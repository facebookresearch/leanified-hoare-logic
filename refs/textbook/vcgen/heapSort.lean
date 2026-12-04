open LHL.Vcgen LHL.Bench.Textbook.HeapSort

/-- The heap property at node `i` within `[0, hi)`. -/
def heapSort_HeapAt (l : List Int) (i hi : Nat) : Prop :=
  (2 * i + 1 < hi → l[2 * i + 1]?.getD 0 ≤ l[i]?.getD 0) ∧
  (2 * i + 2 < hi → l[2 * i + 2]?.getD 0 ≤ l[i]?.getD 0)

/-- Sifting down from `r` within `[0, hi)`: a permutation of `A0`, a sorted tail `[hi, N)`
bounding the front, the heap property from `lo` except at `r`, and `r`'s children bounded by
`r`'s parent. -/
def heapSort_Sd (A0 : List Int) (N : Nat) (hi : Int) (lo : Nat) (l : List Int) (r : Int) : Prop :=
  0 ≤ hi ∧ hi.toNat ≤ N ∧ l.length = N ∧ (lo : Int) ≤ r ∧ l.Perm A0 ∧
  (∀ i j : Nat, hi.toNat ≤ i → i < j → j < N → l[i]?.getD 0 ≤ l[j]?.getD 0) ∧
  (∀ k j : Nat, k < hi.toNat → hi.toNat ≤ j → j < N → l[k]?.getD 0 ≤ l[j]?.getD 0) ∧
  (∀ i, lo ≤ i → i ≠ r.toNat → heapSort_HeapAt l i hi.toNat) ∧
  (∀ i, lo ≤ i → (2 * i + 1 = r.toNat ∨ 2 * i + 2 = r.toNat) →
    ∀ d, (d = 2 * r.toNat + 1 ∨ d = 2 * r.toNat + 2) → d < hi.toNat → l[d]?.getD 0 ≤ l[i]?.getD 0)

/-- `c` is the larger child of `r` within `[0, hi)`. -/
def heapSort_Child (l : List Int) (hi r c : Int) : Prop :=
  (c = 2 * r + 1 ∨ c = 2 * r + 2) ∧ c < hi ∧
  ∀ d, (d = 2 * r.toNat + 1 ∨ d = 2 * r.toNat + 2) → d < hi.toNat → l[d]?.getD 0 ≤ l[c.toNat]?.getD 0

/-- Building: the heap property holds from `h + 1`. -/
def heapSort_B (A0 : List Int) (N : Nat) (l : List Int) (h : Int) : Prop :=
  l.length = N ∧ l.Perm A0 ∧ -1 ≤ h ∧ h ≤ (N : Int) / 2 - 1 ∧
  ∀ i, (h + 1).toNat ≤ i → heapSort_HeapAt l i N

/-- Extracting: a heap on `[0, e]`, a sorted tail `(e, N)` bounding the front. -/
def heapSort_E (A0 : List Int) (N : Nat) (l : List Int) (e : Int) : Prop :=
  l.length = N ∧ l.Perm A0 ∧ -1 ≤ e ∧ e ≤ (N : Int) - 1 ∧
  (∀ i, heapSort_HeapAt l i (e.toNat + 1)) ∧
  (∀ i j : Nat, e.toNat + 1 ≤ i → i < j → j < N → l[i]?.getD 0 ≤ l[j]?.getD 0) ∧
  (∀ k j : Nat, k < e.toNat + 1 → e.toNat + 1 ≤ j → j < N → l[k]?.getD 0 ≤ l[j]?.getD 0)

/-- Loop 1 (build). -/
def heapSort_inv1 : Inv := fun σ₀ σ =>
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧
  heapSort_B (σ₀.glob.arrs "a") (σ₀.glob.vars "n").toNat (σ.glob.arrs "a") (σ.loc "h")

/-- Loop 2 (sift down from `h`), and the cut after its `IF`. -/
def heapSort_inv2 : Inv := fun σ₀ σ =>
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "h" ∧ σ.loc "h" ≤ σ₀.glob.vars "n" / 2 - 1 ∧
  heapSort_Sd (σ₀.glob.arrs "a") (σ₀.glob.vars "n").toNat (σ₀.glob.vars "n") (σ.loc "h").toNat
    (σ.glob.arrs "a") (σ.loc "rt")

/-- The cut after loop 2's `WHEN`. -/
def heapSort_cut1 : Inv := fun σ₀ σ =>
  heapSort_inv2 σ₀ σ ∧ heapSort_Child (σ.glob.arrs "a") (σ₀.glob.vars "n") (σ.loc "rt") (σ.loc "c")

/-- Loop 3 (extract). -/
def heapSort_inv3 : Inv := fun σ₀ σ =>
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ σ.loc "h" < 0 ∧
  heapSort_E (σ₀.glob.arrs "a") (σ₀.glob.vars "n").toNat (σ.glob.arrs "a") (σ.loc "e")

/-- Loop 4 (sift down from the root), and the cut after its `IF`. -/
def heapSort_inv4 : Inv := fun σ₀ σ =>
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ σ.loc "h" < 0 ∧ 1 ≤ σ.loc "e" ∧
  σ.loc "e" ≤ σ₀.glob.vars "n" - 1 ∧
  heapSort_Sd (σ₀.glob.arrs "a") (σ₀.glob.vars "n").toNat (σ.loc "e") 0 (σ.glob.arrs "a") (σ.loc "rt")

/-- The cut after loop 4's `WHEN`. -/
def heapSort_cut3 : Inv := fun σ₀ σ =>
  heapSort_inv4 σ₀ σ ∧ heapSort_Child (σ.glob.arrs "a") (σ.loc "e") (σ.loc "rt") (σ.loc "c")

/-! ## List theory -/

theorem heapSort_getD_set_self {l : List Int} {i : Nat} {v : Int} (h : i < l.length) :
    (l.set i v)[i]?.getD 0 = v := by
  rw [List.getElem?_set_self h]; rfl

theorem heapSort_getD_set_ne {l : List Int} {i j : Nat} {v : Int} (h : j ≠ i) :
    (l.set i v)[j]?.getD 0 = l[j]?.getD 0 := by
  rw [List.getElem?_set_ne (Ne.symm h)]

theorem heapSort_getD_eq {l : List Int} {i : Nat} (h : i < l.length) : l[i]?.getD 0 = l[i] := by
  rw [List.getElem?_eq_getElem h]; rfl

/-- The array with cells `i` and `j` swapped (the program's three assignments). -/
def heapSort_swp (l : List Int) (i j : Nat) : List Int :=
  (l.set i (l[j]?.getD 0)).set j (l[i]?.getD 0)

theorem heapSort_swp_len (l : List Int) (i j : Nat) : (heapSort_swp l i j).length = l.length := by
  simp [heapSort_swp]

theorem heapSort_swp_at_i {l : List Int} {i j : Nat} (hi : i < l.length) (hij : i ≠ j) :
    (heapSort_swp l i j)[i]?.getD 0 = l[j]?.getD 0 := by
  rw [heapSort_swp, heapSort_getD_set_ne hij, heapSort_getD_set_self hi]

theorem heapSort_swp_at_j {l : List Int} {i j : Nat} (hj : j < l.length) :
    (heapSort_swp l i j)[j]?.getD 0 = l[i]?.getD 0 := by
  rw [heapSort_swp, heapSort_getD_set_self (by rw [List.length_set]; omega)]

theorem heapSort_swp_at_ne {l : List Int} {i j k : Nat} (h1 : k ≠ i) (h2 : k ≠ j) :
    (heapSort_swp l i j)[k]?.getD 0 = l[k]?.getD 0 := by
  rw [heapSort_swp, heapSort_getD_set_ne h2, heapSort_getD_set_ne h1]

theorem heapSort_swp_perm {l : List Int} {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    (heapSort_swp l i j).Perm l := by
  rw [heapSort_swp, heapSort_getD_eq hj, heapSort_getD_eq hi]
  exact List.set_set_perm hi hj

theorem heapSort_swp_src {l : List Int} {i j hi : Nat} (h1 : i < hi) (h2 : j < hi)
    (hl : hi ≤ l.length) (hij : i ≠ j) :
    ∀ k, k < hi → ∃ k', k' < hi ∧ (heapSort_swp l i j)[k]?.getD 0 = l[k']?.getD 0 := by
  intro k hk
  by_cases hki : k = i
  · exact ⟨j, h2, by rw [hki]; exact heapSort_swp_at_i (by omega) hij⟩
  · by_cases hkj : k = j
    · exact ⟨i, h1, by rw [hkj]; exact heapSort_swp_at_j (by omega)⟩
    · exact ⟨k, hk, heapSort_swp_at_ne hki hkj⟩

theorem heapSort_sorted_of_getD {l : List Int}
    (h : ∀ i j : Nat, j < l.length → i < j → l[i]?.getD 0 ≤ l[j]?.getD 0) :
    List.Pairwise (fun x1 x2 => x1 ≤ x2) l := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [← heapSort_getD_eq hi, ← heapSort_getD_eq hj]
  exact h i j hj hij

/-! ## Heaps -/

theorem heapSort_root_max {l : List Int} {hi : Nat}
    (h : ∀ i, heapSort_HeapAt l i hi) : ∀ i, i < hi → l[i]?.getD 0 ≤ l[0]?.getD 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hlt
    match i, hlt with
    | 0, _ => exact Int.le_refl _
    | (i+1), hlt =>
      have hp : i / 2 < i + 1 := by omega
      have hd : i + 1 = 2 * (i / 2) + 1 ∨ i + 1 = 2 * (i / 2) + 2 := by omega
      have hstep : l[i + 1]?.getD 0 ≤ l[i / 2]?.getD 0 := by
        rcases hd with hd | hd
        · rw [hd]; exact (h (i / 2)).1 (by omega)
        · rw [hd]; exact (h (i / 2)).2 (by omega)
      exact Int.le_trans hstep (ih (i / 2) hp (by omega))

theorem heapSort_heapat_swap {l : List Int} {lo P Cv hi : Nat}
    (hcv : Cv = 2 * P + 1 ∨ Cv = 2 * P + 2) (hcvhi : Cv < hi) (hhiL : hi ≤ l.length)
    (hlt : l[P]?.getD 0 < l[Cv]?.getD 0)
    (hmax : ∀ d, (d = 2 * P + 1 ∨ d = 2 * P + 2) → d < hi → l[d]?.getD 0 ≤ l[Cv]?.getD 0)
    (hheap : ∀ i, lo ≤ i → i ≠ P → heapSort_HeapAt l i hi)
    (hpar : ∀ i, lo ≤ i → (2 * i + 1 = P ∨ 2 * i + 2 = P) →
      ∀ d, (d = 2 * P + 1 ∨ d = 2 * P + 2) → d < hi → l[d]?.getD 0 ≤ l[i]?.getD 0)
    (hlop : lo ≤ P) :
    (∀ i, lo ≤ i → i ≠ Cv → heapSort_HeapAt (heapSort_swp l P Cv) i hi)
      ∧ (∀ i, lo ≤ i → (2 * i + 1 = Cv ∨ 2 * i + 2 = Cv) →
          ∀ d, (d = 2 * Cv + 1 ∨ d = 2 * Cv + 2) → d < hi →
            (heapSort_swp l P Cv)[d]?.getD 0 ≤ (heapSort_swp l P Cv)[i]?.getD 0) := by
  have hPne : P ≠ Cv := by omega
  have hatP : (heapSort_swp l P Cv)[P]?.getD 0 = l[Cv]?.getD 0 := heapSort_swp_at_i (by omega) hPne
  have hatC : (heapSort_swp l P Cv)[Cv]?.getD 0 = l[P]?.getD 0 := heapSort_swp_at_j (by omega)
  constructor
  · intro i hlo hiC
    by_cases hiP : i = P
    · subst hiP
      refine ⟨fun hd => ?_, fun hd => ?_⟩
      · rw [hatP]
        by_cases hdc : 2 * i + 1 = Cv
        · rw [hdc, hatC]; omega
        · rw [heapSort_swp_at_ne (by omega) hdc]; exact hmax _ (.inl rfl) hd
      · rw [hatP]
        by_cases hdc : 2 * i + 2 = Cv
        · rw [hdc, hatC]; omega
        · rw [heapSort_swp_at_ne (by omega) hdc]; exact hmax _ (.inr rfl) hd
    · have hbase := hheap i hlo hiP
      refine ⟨fun hd => ?_, fun hd => ?_⟩ <;> rw [heapSort_swp_at_ne hiP hiC]
      · by_cases hdc : 2 * i + 1 = Cv
        · exact absurd (by omega : i = P) hiP
        · by_cases hdp : 2 * i + 1 = P
          · rw [hdp, hatP]; exact hpar i hlo (.inl hdp) Cv hcv hcvhi
          · rw [heapSort_swp_at_ne hdp hdc]; exact hbase.1 hd
      · by_cases hdc : 2 * i + 2 = Cv
        · exact absurd (by omega : i = P) hiP
        · by_cases hdp : 2 * i + 2 = P
          · rw [hdp, hatP]; exact hpar i hlo (.inr hdp) Cv hcv hcvhi
          · rw [heapSort_swp_at_ne hdp hdc]; exact hbase.2 hd
  · intro i hlo hiC d hd hdhi
    have hiP : i = P := by omega
    subst hiP
    have hCheap := hheap Cv (by omega) (by omega)
    rw [hatP, heapSort_swp_at_ne (by omega) (by omega)]
    rcases hd with hd | hd
    · rw [hd]; exact hCheap.1 (by omega)
    · rw [hd]; exact hCheap.2 (by omega)

theorem heapSort_heapat_noswap {l : List Int} {lo P Cv hi : Nat}
    (hle : l[Cv]?.getD 0 ≤ l[P]?.getD 0)
    (hmax : ∀ d, (d = 2 * P + 1 ∨ d = 2 * P + 2) → d < hi → l[d]?.getD 0 ≤ l[Cv]?.getD 0)
    (hheap : ∀ i, lo ≤ i → i ≠ P → heapSort_HeapAt l i hi) :
    ∀ i, lo ≤ i → heapSort_HeapAt l i hi := by
  intro i hlo
  by_cases hiP : i = P
  · subst hiP
    exact ⟨fun hd => Int.le_trans (hmax _ (.inl rfl) hd) hle,
           fun hd => Int.le_trans (hmax _ (.inr rfl) hd) hle⟩
  · exact hheap i hlo hiP

theorem heapSort_extract_bounds {l : List Int} {E N : Nat}
    (hheap : ∀ i, heapSort_HeapAt l i (E + 1)) (hE : 1 ≤ E) (hEN : E < N) (hlN : l.length = N)
    (hsuf : ∀ i j : Nat, E + 1 ≤ i → i < j → j < N → l[i]?.getD 0 ≤ l[j]?.getD 0)
    (hroot : ∀ k j : Nat, k < E + 1 → E + 1 ≤ j → j < N → l[k]?.getD 0 ≤ l[j]?.getD 0) :
    (∀ i j : Nat, E ≤ i → i < j → j < N →
        (heapSort_swp l 0 E)[i]?.getD 0 ≤ (heapSort_swp l 0 E)[j]?.getD 0)
      ∧ (∀ k j : Nat, k < E → E ≤ j → j < N →
          (heapSort_swp l 0 E)[k]?.getD 0 ≤ (heapSort_swp l 0 E)[j]?.getD 0)
      ∧ (∀ i, i ≠ 0 → heapSort_HeapAt (heapSort_swp l 0 E) i E) := by
  have hmax := heapSort_root_max hheap
  have hEl : E < l.length := by omega
  have h0l : 0 < l.length := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hij hj
    rw [heapSort_swp_at_ne (k := j) (by omega) (by omega)]
    rcases Nat.eq_or_lt_of_le hi with hiE | hiE
    · rw [← hiE, heapSort_swp_at_j hEl]; exact hroot 0 j (by omega) (by omega) hj
    · rw [heapSort_swp_at_ne (k := i) (by omega) (by omega)]; exact hsuf i j (by omega) hij hj
  · intro k j hk hj hjN
    have hkval : (heapSort_swp l 0 E)[k]?.getD 0 ≤ l[0]?.getD 0 := by
      by_cases hk0 : k = 0
      · rw [hk0, heapSort_swp_at_i h0l (by omega)]; exact hmax E (by omega)
      · rw [heapSort_swp_at_ne hk0 (by omega)]; exact hmax k (by omega)
    rcases Nat.eq_or_lt_of_le hj with hjE | hjE
    · rw [← hjE, heapSort_swp_at_j hEl]; exact hkval
    · rw [heapSort_swp_at_ne (k := j) (by omega) (by omega)]
      exact Int.le_trans hkval (hroot 0 j (by omega) (by omega) hjN)
  · intro i hi0
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · rw [heapSort_swp_at_ne (k := 2 * i + 1) (by omega) (by omega),
        heapSort_swp_at_ne (k := i) hi0 (by omega)]
      exact (hheap i).1 (by omega)
    · rw [heapSort_swp_at_ne (k := 2 * i + 2) (by omega) (by omega),
        heapSort_swp_at_ne (k := i) hi0 (by omega)]
      exact (hheap i).2 (by omega)

theorem heapSort_tail_swp {l : List Int} {P Cv hi N : Nat} (hP : P < hi) (hC : Cv < hi)
    (hPC : P ≠ Cv) (hhiN : hi ≤ N) (hlN : l.length = N)
    (h1 : ∀ i j : Nat, hi ≤ i → i < j → j < N → l[i]?.getD 0 ≤ l[j]?.getD 0)
    (h2 : ∀ k j : Nat, k < hi → hi ≤ j → j < N → l[k]?.getD 0 ≤ l[j]?.getD 0) :
    (∀ i j : Nat, hi ≤ i → i < j → j < N →
        (heapSort_swp l P Cv)[i]?.getD 0 ≤ (heapSort_swp l P Cv)[j]?.getD 0)
      ∧ (∀ k j : Nat, k < hi → hi ≤ j → j < N →
          (heapSort_swp l P Cv)[k]?.getD 0 ≤ (heapSort_swp l P Cv)[j]?.getD 0) := by
  refine ⟨?_, ?_⟩
  · intro i j hi1 hij hj
    rw [heapSort_swp_at_ne (k := i) (by omega) (by omega),
      heapSort_swp_at_ne (k := j) (by omega) (by omega)]
    exact h1 i j hi1 hij hj
  · intro k j hk hj hjN
    rw [heapSort_swp_at_ne (k := j) (by omega) (by omega)]
    obtain ⟨m, hm, he⟩ := heapSort_swp_src (l := l) hP hC (show hi ≤ l.length by omega) hPC k hk
    rw [he]
    exact h2 m j hm hj hjN

/-! ## The conditions, one lemma each -/

theorem heapSort_init (A0 : List Int) (n : Int) (h0 : 0 ≤ n) (hl : A0.length = n.toNat) :
    heapSort_B A0 n.toNat A0 (n / 2 - 1) :=
  ⟨hl, List.Perm.refl _, by omega, by omega, fun i hi => ⟨fun hd => by omega, fun hd => by omega⟩⟩

theorem heapSort_sd_init {A0 l : List Int} {n h : Int} (h0 : 0 ≤ n) (hb : heapSort_B A0 n.toNat l h)
    (hh : 0 ≤ h) : heapSort_Sd A0 n.toNat n h.toNat l h := by
  obtain ⟨hl, hp, h1, h2, hheap⟩ := hb
  refine ⟨h0, by omega, hl, by omega, hp, fun i j h1 h2 h3 => by omega,
    fun k j h1 h2 h3 => by omega, fun i hi hne => hheap i (by omega), ?_⟩
  intro i hi hr; omega

theorem heapSort_child_right {l : List Int} {hi r : Int} (hr : 0 ≤ r) (h2 : 2 * r + 1 + 1 < hi)
    (hlt : l[(2 * r + 1).toNat]?.getD 0 < l[(2 * r + 1 + 1).toNat]?.getD 0) :
    heapSort_Child l hi r (2 * r + 1 + 1) := by
  refine ⟨Or.inr (by omega), h2, fun d hd hdhi => ?_⟩
  rcases hd with rfl | rfl
  · rw [show 2 * r.toNat + 1 = (2 * r + 1).toNat by omega]; exact Int.le_of_lt hlt
  · rw [show 2 * r.toNat + 2 = (2 * r + 1 + 1).toNat by omega]; exact Int.le_refl _

theorem heapSort_child_left {l : List Int} {hi r : Int} (hr : 0 ≤ r) (h1 : 2 * r + 1 < hi)
    (hle : 2 * r + 1 + 1 < hi → l[(2 * r + 1 + 1).toNat]?.getD 0 ≤ l[(2 * r + 1).toNat]?.getD 0) :
    heapSort_Child l hi r (2 * r + 1) := by
  refine ⟨Or.inl rfl, h1, fun d hd hdhi => ?_⟩
  rcases hd with rfl | rfl
  · rw [show 2 * r.toNat + 1 = (2 * r + 1).toNat by omega]; exact Int.le_refl _
  · rw [show 2 * r.toNat + 2 = (2 * r + 1 + 1).toNat by omega]; exact hle (by omega)

theorem heapSort_sd_swap {A0 l : List Int} {N : Nat} {hi r c : Int} {lo : Nat}
    (hs : heapSort_Sd A0 N hi lo l r) (hc : heapSort_Child l hi r c)
    (hlt : l[r.toNat]?.getD 0 < l[c.toNat]?.getD 0) :
    heapSort_Sd A0 N hi lo (heapSort_swp l r.toNat c.toNat) c := by
  obtain ⟨h0, hN, hlen, hlo, hperm, hsuf, hbnd, hheap, hpar⟩ := hs
  obtain ⟨hcv, hchi, hmax⟩ := hc
  have hcv' : c.toNat = 2 * r.toNat + 1 ∨ c.toNat = 2 * r.toNat + 2 := by omega
  have hsw := heapSort_heapat_swap (l := l) (lo := lo) (P := r.toNat) (Cv := c.toNat) (hi := hi.toNat)
    hcv' (by omega) (by omega) hlt hmax hheap hpar (by omega)
  have htl := heapSort_tail_swp (l := l) (P := r.toNat) (Cv := c.toNat) (hi := hi.toNat) (N := N)
    (by omega) (by omega) (by omega) hN hlen hsuf hbnd
  exact ⟨h0, hN, by rw [heapSort_swp_len]; exact hlen, by omega,
    (heapSort_swp_perm (by omega) (by omega)).trans hperm, htl.1, htl.2, hsw.1, hsw.2⟩

theorem heapSort_sd_stop {A0 l : List Int} {N : Nat} {hi r c : Int} {lo : Nat}
    (hs : heapSort_Sd A0 N hi lo l r) (hc : heapSort_Child l hi r c)
    (hle : l[c.toNat]?.getD 0 ≤ l[r.toNat]?.getD 0) {r' : Int} (hr' : r' = hi) :
    heapSort_Sd A0 N hi lo l r' := by
  rw [hr']
  obtain ⟨h0, hN, hlen, hlo, hperm, hsuf, hbnd, hheap, hpar⟩ := hs
  obtain ⟨hcv, hchi, hmax⟩ := hc
  have hall := heapSort_heapat_noswap (lo := lo) (P := r.toNat) (Cv := c.toNat) (hi := hi.toNat)
    hle hmax hheap
  refine ⟨h0, hN, hlen, by omega, hperm, hsuf, hbnd, fun i hlo' _ => hall i hlo', ?_⟩
  intro i _ _ d hd hdhi; omega

theorem heapSort_sd_done {A0 l : List Int} {n h r : Int} (h0 : 0 ≤ n) (hh : 0 ≤ h)
    (hh2 : h ≤ n / 2 - 1) (hs : heapSort_Sd A0 n.toNat n h.toNat l r) (hr : n ≤ 2 * r + 1) :
    heapSort_B A0 n.toNat l (h - 1) := by
  obtain ⟨_, _, hlen, hlo, hperm, _, _, hheap, _⟩ := hs
  refine ⟨hlen, hperm, by omega, ?_, fun i hi => ?_⟩
  · omega
  · by_cases hir : i = r.toNat
    · subst hir; exact ⟨fun hd => by omega, fun hd => by omega⟩
    · exact hheap i (by omega) hir

theorem heapSort_e_init {A0 l : List Int} {n h : Int} (h0 : 0 ≤ n)
    (hb : heapSort_B A0 n.toNat l h) (hh : h < 0) {e : Int} (he : e = n - 1) :
    heapSort_E A0 n.toNat l e := by
  rw [he]
  obtain ⟨hl, hp, h1, h2, hheap⟩ := hb
  refine ⟨hl, hp, by omega, by omega, fun i => ?_, fun i j h1 h2 h3 => by omega,
    fun k j h1 h2 h3 => by omega⟩
  by_cases hN : 1 ≤ n
  · rw [show (n - 1).toNat + 1 = n.toNat by omega]; exact hheap i (by omega)
  · exact ⟨fun hd => by omega, fun hd => by omega⟩

theorem heapSort_sd4_init {A0 l : List Int} {N : Nat} {e : Int} (he : heapSort_E A0 N l e)
    (h1 : 1 ≤ e) (h2 : e ≤ (N : Int) - 1) : heapSort_Sd A0 N e 0 (heapSort_swp l 0 e.toNat) 0 := by
  obtain ⟨hl, hp, _, _, hheap, hsuf, hroot⟩ := he
  have hx := heapSort_extract_bounds (E := e.toNat) (N := N) hheap (by omega) (by omega) hl hsuf hroot
  refine ⟨by omega, by omega, by rw [heapSort_swp_len]; exact hl, by omega,
    (heapSort_swp_perm (by omega) (by omega)).trans hp, hx.1, hx.2.1,
    fun i _ hne => hx.2.2 i (by simpa using hne), ?_⟩
  intro i _ hr; omega

theorem heapSort_e_step {A0 l : List Int} {N : Nat} {e r : Int} (h1 : 1 ≤ e) (h2 : e ≤ (N : Int) - 1)
    (hs : heapSort_Sd A0 N e 0 l r) (hr : e ≤ 2 * r + 1) : heapSort_E A0 N l (e - 1) := by
  obtain ⟨_, _, hlen, hlo, hperm, hsuf, hbnd, hheap, _⟩ := hs
  refine ⟨hlen, hperm, by omega, by omega, fun i => ?_, fun i j hi hij hj => ?_,
    fun k j hk hj hjN => ?_⟩
  · rw [show (e - 1).toNat + 1 = e.toNat by omega]
    by_cases hir : i = r.toNat
    · subst hir; exact ⟨fun hd => by omega, fun hd => by omega⟩
    · exact hheap i (by omega) hir
  · exact hsuf i j (by omega) hij hj
  · exact hbnd k j (by omega) (by omega) hjN

theorem heapSort_post {A0 l : List Int} {N : Nat} {e : Int} (he : heapSort_E A0 N l e) (h1 : e < 1) :
    List.Pairwise (fun x1 x2 => x1 ≤ x2) l ∧ l.Perm A0 := by
  obtain ⟨hl, hp, h0, _, _, hsuf, hroot⟩ := he
  refine ⟨heapSort_sorted_of_getD fun i j hj hij => ?_, hp⟩
  by_cases hi0 : i = 0
  · subst hi0; exact hroot 0 j (by omega) (by omega) (by omega)
  · exact hsuf i j (by omega) hij (by omega)

theorem heapSort_vc : MainVC program [] spec [heapSort_inv1, heapSort_inv2, heapSort_inv3, heapSort_inv4]
    [some heapSort_cut1, some heapSort_inv2, some heapSort_cut3, some heapSort_inv4] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, heapSort_inv1, heapSort_inv2, heapSort_inv3,
    heapSort_inv4, heapSort_cut1, heapSort_cut3]
  vc_intros
  vc_entry
  all_goals try (first | rfl | omega | assumption)
  all_goals try (simp only [heapSort_Sd, heapSort_Child, heapSort_B, heapSort_E] at *; omega)
  all_goals try (have hsd := (‹heapSort_Sd _ _ _ _ _ _›).2.2.2.1)
  all_goals try (have hE := (‹heapSort_E _ _ _ _›).2.2.2.1)
  all_goals first
    | exact heapSort_init _ _ hpre hpre_1
    | exact heapSort_sd_init hpre ‹_› ‹_›
    | exact heapSort_child_right (by omega) (by omega) ‹_›
    | exact heapSort_child_left (by omega) (by omega) (fun h => (Or.resolve_left ‹_ ∨ _ ∧ _› (by omega)).2)
    | exact heapSort_sd_swap ‹_› ‹_› ‹_›
    | exact heapSort_sd_stop ‹_› ‹_› ‹_› (by omega)
    | exact heapSort_sd_done hpre (by omega) (by omega) ‹_› (by omega)
    | exact heapSort_e_init hpre ‹_› ‹_› (by omega)
    | exact heapSort_sd4_init ‹_› (by omega) (by omega)
    | exact heapSort_e_step (by omega) (by omega) ‹_› (by omega)
    | exact (heapSort_post ‹_› (by omega)).1
    | exact (heapSort_post ‹_› (by omega)).2

theorem heapSort_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.HeapSort.spec LHL.Bench.Textbook.HeapSort.program :=
  .of_main heapSort_vc
