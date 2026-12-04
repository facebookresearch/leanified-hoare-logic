open LHL.Vcgen LHL.Bench.Textbook.DedupSorted

theorem dedupSorted_snoc : ∀ (l : List Int) (y x : Int),
    dedupAdj (l ++ [y, x]) = if x = y then dedupAdj (l ++ [y]) else dedupAdj (l ++ [y]) ++ [x]
  | [], y, x => by
      by_cases h : x = y
      · subst h; simp [dedupAdj]
      · simp [dedupAdj, h, Ne.symm h]
  | [z], y, x => by
      by_cases h : x = y
      · subst h
        by_cases h2 : z = x <;> simp [dedupAdj, h2]
      · by_cases h2 : z = y <;> simp [dedupAdj, h2, h, Ne.symm h]
  | z :: w :: rest, y, x => by
      have ih := dedupSorted_snoc (w :: rest) y x
      by_cases h2 : z = w
      · simp only [List.cons_append, dedupAdj, h2, beq_self_eq_true, ite_true] at *
        exact ih
      · simp only [List.cons_append, dedupAdj] at *
        rw [show (z == w) = false from by simp [h2]]
        simp only [ih]
        by_cases h : x = y <;> simp [h]

theorem dedupSorted_take_snoc {l : List Int} {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]?.getD 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp

theorem dedupSorted_take_succ {l : List Int} {k : Nat} (h1 : 1 ≤ k) (h : k < l.length) :
    dedupAdj (l.take (k + 1)) =
      if l[k]?.getD 0 = l[k - 1]?.getD 0 then dedupAdj (l.take k)
      else dedupAdj (l.take k) ++ [l[k]?.getD 0] := by
  have hk : l.take k = l.take (k - 1) ++ [l[k - 1]?.getD 0] := by
    rw [show k = (k - 1) + 1 from by omega]
    exact dedupSorted_take_snoc (by omega)
  have hk1 : l.take (k + 1) = l.take (k - 1) ++ [l[k - 1]?.getD 0, l[k]?.getD 0] := by
    rw [dedupSorted_take_snoc h, hk]; simp
  rw [hk1, dedupSorted_snoc, ← hk]

theorem dedupSorted_take_set {l : List Int} {m : Nat} {v : Int} (h : m < l.length) :
    (l.set m v).take (m + 1) = l.take m ++ [v] := by
  rw [List.take_add_one, List.take_set, List.set_eq_of_length_le (by simp; omega),
    List.getElem?_set_self (by omega)]
  rfl

/-- The loop invariant: integers and `a` unchanged, `|b| = n`, `1 ≤ m ≤ i ≤ n`,
    `b[0..m)` collapses `a[0..i)`, and `b[m - 1] = a[i - 1]`. -/
def dedupSorted_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧
  (σ.glob.arrs "b").length = a.length ∧
  1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧ 1 ≤ σ.loc "m" ∧ σ.loc "m" ≤ σ.loc "i" ∧
  (σ.glob.arrs "b").take (σ.loc "m").toNat = dedupAdj (a.take (σ.loc "i").toNat) ∧
  (σ.glob.arrs "b")[(σ.loc "m" - 1).toNat]?.getD 0 = a[(σ.loc "i").toNat - 1]?.getD 0

theorem dedupSorted_vc : MainVC program [] spec [dedupSorted_inv] := by
  vc_gen [program, mainBody, spec, LenIs, Sorted, dedupSorted_inv]
  vc_intros
  all_goals clear hentry
  vc_arith
  case while1.entry =>
    generalize σ₀.glob.arrs "a" = a at *
    generalize σ₀.glob.arrs "b" = b at *
    match a, b, hpre_1, hpre_3 with
    | x :: _, y :: _, _, _ => simp [dedupAdj]
    | [], _, h, _ => simp at h; omega
    | _ :: _, [], _, h => simp at h; omega
  case while1.inductive.if1_then =>
    rw [show (σw1.loc "m" + 1).toNat = (σw1.loc "m").toNat + 1 by omega,
      show (σw1.loc "i" + 1).toNat = (σw1.loc "i").toNat + 1 by omega,
      dedupSorted_take_set (by omega), inv1_8, dedupSorted_take_succ (by omega) h_1,
      ite_eq_right (by rw [← inv1_9]; exact cond1)]
  case while1.inductive.if1_else =>
    rw [show (σw1.loc "i" + 1).toNat = (σw1.loc "i").toNat + 1 by omega,
      inv1_8, dedupSorted_take_succ (by omega) h_1, ite_eq_left (by rw [← inv1_9]; exact cond1)]

theorem dedupSorted_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.DedupSorted.spec LHL.Bench.Textbook.DedupSorted.program :=
  .of_main dedupSorted_vc
