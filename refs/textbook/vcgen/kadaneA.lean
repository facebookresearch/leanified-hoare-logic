open LHL.Vcgen LHL.Bench.Textbook.KadaneA

/-- The sum of the first `k` elements. -/
def kadaneA_psum (xs : List Int) (k : Nat) : Int := (xs.take k).sum

theorem kadaneA_psum_succ (xs : List Int) (k : Nat) (h : k < xs.length) :
    kadaneA_psum xs (k + 1) = kadaneA_psum xs k + xs[k]?.getD 0 := by
  unfold kadaneA_psum
  rw [List.take_add_one, List.sum_append]
  simp [List.getElem?_eq_getElem h]

theorem kadaneA_psum_seg (xs : List Int) (i l : Nat) :
    ((xs.drop i).take l).sum = kadaneA_psum xs (i + l) - kadaneA_psum xs i := by
  unfold kadaneA_psum
  rw [List.take_add, List.sum_append]
  omega

theorem kadaneA_slice_iff (xs : List Int) (s : Int) :
    Slice xs s ↔ ∃ j k, j < k ∧ k ≤ xs.length ∧ s = kadaneA_psum xs k - kadaneA_psum xs j := by
  constructor
  · intro ⟨i, l, hl, hle, hs⟩
    exact ⟨i, i + l, by omega, hle, by rw [hs, kadaneA_psum_seg]⟩
  · intro ⟨j, k, hjk, hk, hs⟩
    exact ⟨j, k - j, by omega, by omega, by
      rw [hs, kadaneA_psum_seg, show j + (k - j) = k from by omega]⟩

/-- What the loop knows about `best` (attained by a slice of `a[0..m)`, bounding all
    of them) and `cur` (the same for slices ending at `m`). -/
def kadaneA_P (xs : List Int) (m : Nat) (best cur : Int) : Prop :=
  (∃ j k, j < k ∧ k ≤ m ∧ best = kadaneA_psum xs k - kadaneA_psum xs j) ∧
  (∀ j k, j < k → k ≤ m → kadaneA_psum xs k - kadaneA_psum xs j ≤ best) ∧
  (∃ j, j < m ∧ cur = kadaneA_psum xs m - kadaneA_psum xs j) ∧
  (∀ j, j < m → kadaneA_psum xs m - kadaneA_psum xs j ≤ cur)

/-- One iteration of the body. -/
theorem kadaneA_step {xs : List Int} {m : Nat} {best cur cur' best' : Int} (hm : m < xs.length)
    (hP : kadaneA_P xs m best cur)
    (hcur : (xs[m]?.getD 0 < cur + xs[m]?.getD 0 ∧ cur' = cur + xs[m]?.getD 0) ∨
      (cur + xs[m]?.getD 0 ≤ xs[m]?.getD 0 ∧ cur' = xs[m]?.getD 0))
    (hbest : (best < cur' ∧ best' = cur') ∨ (cur' ≤ best ∧ best' = best)) :
    kadaneA_P xs (m + 1) best' cur' := by
  obtain ⟨⟨bj, bk, hbjk, hbk, hbv⟩, hbB, ⟨cj, hcj, hcv⟩, hcD⟩ := hP
  have hs := kadaneA_psum_succ xs m hm
  have hC : ∃ j, j < m + 1 ∧ cur' = kadaneA_psum xs (m + 1) - kadaneA_psum xs j := by
    rcases hcur with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
    · exact ⟨cj, by omega, by omega⟩
    · exact ⟨m, by omega, by omega⟩
  have hD : ∀ j, j < m + 1 → kadaneA_psum xs (m + 1) - kadaneA_psum xs j ≤ cur' := by
    intro j hj
    rcases Nat.lt_or_ge j m with hlt | hge
    · have := hcD j hlt
      rcases hcur with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ <;> omega
    · obtain rfl : j = m := by omega
      rcases hcur with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ <;> omega
  refine ⟨?_, ?_, hC, hD⟩
  · rcases hbest with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
    · obtain ⟨j, hj, hcv⟩ := hC
      exact ⟨j, m + 1, by omega, by omega, hcv⟩
    · exact ⟨bj, bk, hbjk, by omega, hbv⟩
  · intro j k hjk hk
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · have := hbB j k hjk (by omega)
      rcases hbest with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ <;> omega
    · obtain rfl : k = m + 1 := by omega
      have := hD j (by omega)
      rcases hbest with ⟨hg, rfl⟩ | ⟨hg, rfl⟩ <;> omega

/-- The loop invariant: globals unchanged, `1 ≤ i ≤ n`, and `kadaneA_P` at `i`. -/
def kadaneA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  kadaneA_P (σ₀.glob.arrs "a") (σ.loc "i").toNat (σ.loc "best") (σ.loc "cur")

theorem kadaneA_vc : MainVC program [] spec [kadaneA_inv] := by
  vc_gen [program, mainBody, spec, LenIs, IsMaxSlice, kadaneA_inv]
  vc_intros
  all_goals clear hentry
  vc_arith
  case while1.entry =>
    have h0 : kadaneA_psum (σ₀.glob.arrs "a") 0 = 0 := by simp [kadaneA_psum]
    have h1 := kadaneA_psum_succ (σ₀.glob.arrs "a") 0 (by omega)
    rw [Nat.zero_add] at h1
    refine ⟨⟨0, 1, by omega, by omega, by omega⟩, fun j k hjk hk => ?_, ⟨0, by omega, by omega⟩,
      fun j hj => ?_⟩
    · obtain rfl : j = 0 := by omega
      obtain rfl : k = 1 := by omega
      omega
    · obtain rfl : j = 0 := by omega
      omega
  all_goals try rw [show (σw1.loc "i" + 1).toNat = (σw1.loc "i").toNat + 1 by omega]
  case while1.inductive.if1_then.if2_then =>
    exact kadaneA_step h_1 inv1_4 (Or.inl ⟨cond1, rfl⟩) (Or.inl ⟨cond2, rfl⟩)
  case while1.inductive.if1_then.if2_else =>
    exact kadaneA_step h_1 inv1_4 (Or.inl ⟨cond1, rfl⟩) (Or.inr ⟨cond2, rfl⟩)
  case while1.inductive.if1_else.if2_then =>
    exact kadaneA_step h_1 inv1_4 (Or.inr ⟨cond1, rfl⟩) (Or.inl ⟨cond2, rfl⟩)
  case while1.inductive.if1_else.if2_else =>
    exact kadaneA_step h_1 inv1_4 (Or.inr ⟨cond1, rfl⟩) (Or.inr ⟨cond2, rfl⟩)
  case post =>
    obtain ⟨j, k, hjk, hk, hv⟩ := inv1_4.1
    exact (kadaneA_slice_iff _ _).2 ⟨j, k, hjk, by omega, hv⟩
  case post =>
    obtain ⟨j, k, hjk, hk, hv⟩ := (kadaneA_slice_iff _ _).1 h
    rw [hv]
    exact inv1_4.2.1 j k hjk (by omega)

theorem kadaneA_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.KadaneA.spec LHL.Bench.Textbook.KadaneA.program :=
  .of_main kadaneA_vc
