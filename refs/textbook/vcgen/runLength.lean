open LHL.Vcgen LHL.Bench.Textbook.RunLength

/-- The list the first `m` runs `(val[k], len[k])` stand for. -/
def runLength_decode (val len : List Int) (m : Nat) : List Int :=
  ((val.take m).zip (len.take m)).flatMap (fun vl => List.replicate vl.2.toNat vl.1)

theorem runLength_take_snoc {l : List Int} {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]?.getD 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

theorem runLength_take_set_succ {l : List Int} {m : Nat} {v : Int} (h : m < l.length) :
    (l.set m v).take (m + 1) = l.take m ++ [v] := by
  rw [List.take_add_one, List.getElem?_set_self h, List.take_set,
    List.set_eq_of_length_le (by rw [List.length_take]; omega)]
  rfl

theorem runLength_take_set_self {l : List Int} {m : Nat} {v : Int} :
    (l.set m v).take m = l.take m := by
  rw [List.take_set, List.set_eq_of_length_le (by rw [List.length_take]; omega)]

theorem runLength_decode_step {val len : List Int} {m : Nat} {c : Int}
    (hV : m < val.length) (hL : m < len.length) :
    runLength_decode val (len.set m c) (m + 1) =
      runLength_decode val len m ++ List.replicate c.toNat (val[m]?.getD 0) := by
  rw [runLength_decode, runLength_decode, runLength_take_snoc hV, runLength_take_set_succ hL,
    List.zip_append (by rw [List.length_take, List.length_take]; omega), List.flatMap_append]
  simp

theorem runLength_decode_set {val len : List Int} {m : Nat} {v : Int} :
    runLength_decode (val.set m v) len m = runLength_decode val len m := by
  rw [runLength_decode, runLength_decode, runLength_take_set_self]

theorem runLength_lens_step {len : List Int} {m : Nat} {c : Int} (hL : m < len.length)
    (hold : ∀ l ∈ len.take m, 1 ≤ l) (hc : 1 ≤ c) :
    ∀ l ∈ (len.set m c).take (m + 1), 1 ≤ l := by
  intro l hl
  rw [runLength_take_set_succ hL] at hl
  rcases List.mem_append.mp hl with h | h
  · exact hold l h
  · rw [show l = c by simpa using h]; exact hc

/-- Outer loop: the first `m` runs decode to `a[0..i)`, their lengths are
    positive, adjacent values differ, and the next value differs from the last. -/
def runLength_inv : Inv := fun σ₀ σ =>
  let A := σ.glob.arrs "a"
  let n := σ.glob.vars "n"
  let val := σ.glob.arrs "val"
  let len := σ.glob.arrs "len"
  let m := σ.loc "m"
  let i := σ.loc "i"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ A = σ₀.glob.arrs "a" ∧ A.length = n.toNat ∧
  val.length = n.toNat ∧ len.length = n.toNat ∧
  0 ≤ m ∧ m ≤ i ∧ i ≤ n ∧
  runLength_decode val len m.toNat = A.take i.toNat ∧
  (∀ l ∈ len.take m.toNat, 1 ≤ l) ∧
  (∀ k : Nat, k + 1 < m.toNat → val[k]?.getD 0 ≠ val[k + 1]?.getD 0) ∧
  (0 < m → i < n → A[i.toNat]?.getD 0 ≠ val[m.toNat - 1]?.getD 0)

/-- Inner loop: the current run started at `i - cnt`, all its `cnt` cells equal `val[m]`. -/
def runLength_inv2 : Inv := fun σ₀ σ =>
  let A := σ.glob.arrs "a"
  let n := σ.glob.vars "n"
  let val := σ.glob.arrs "val"
  let len := σ.glob.arrs "len"
  let m := σ.loc "m"
  let i := σ.loc "i"
  let c := σ.loc "cnt"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ A = σ₀.glob.arrs "a" ∧ A.length = n.toNat ∧
  val.length = n.toNat ∧ len.length = n.toNat ∧
  0 ≤ m ∧ 0 ≤ c ∧ m ≤ i - c ∧ i - c < n ∧ i ≤ n ∧
  runLength_decode val len m.toNat = A.take (i - c).toNat ∧
  (∀ l ∈ len.take m.toNat, 1 ≤ l) ∧
  (∀ k : Nat, k + 1 < m.toNat → val[k]?.getD 0 ≠ val[k + 1]?.getD 0) ∧
  (0 < m → val[m.toNat - 1]?.getD 0 ≠ val[m.toNat]?.getD 0) ∧
  A.take i.toNat = A.take (i - c).toNat ++ List.replicate c.toNat (val[m.toNat]?.getD 0) ∧
  (c = 0 → A[i.toNat]?.getD 0 = val[m.toNat]?.getD 0)

theorem runLength_vc : MainVC program [] spec [runLength_inv, runLength_inv2] := by
  vc_gen [program, mainBody, spec, LenIs, runLength_inv, runLength_inv2]
  vc_intros
  vc_entry
  vc_arith
  case while2.entry => rw [runLength_decode_set]; exact inv1_9
  case while2.entry =>
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact inv1_11 k (by omega)
  case while2.entry =>
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    exact fun e => inv1_12 h guard1 (by simpa using e.symm)
  case while2.entry => rw [List.getElem?_set_self (by omega)]; rfl
  case while2.inductive =>
    have hi : (σw2.loc "i").toNat < (σ₀.glob.arrs "a").length := by omega
    rw [show σw2.loc "i" + 1 - (σw2.loc "cnt" + 1) = σw2.loc "i" - σw2.loc "cnt" by omega,
      show (σw2.loc "i" + 1).toNat = (σw2.loc "i").toNat + 1 by omega, runLength_take_snoc hi,
      inv2_15, guard2_2, show (σw2.loc "cnt" + 1).toNat = (σw2.loc "cnt").toNat + 1 by omega,
      List.replicate_succ', List.append_assoc]
  all_goals try (
    have hc : 1 ≤ σw2.loc "cnt" := by
      rcases guard2 with g | ⟨-, g⟩
      · omega
      · exact Int.not_lt.mp fun hc0 => g (inv2_16 (by omega)))
  case while1.inductive =>
    rw [show (σw1.loc "m" + 1).toNat = (σw1.loc "m").toNat + 1 by omega,
      runLength_decode_step (by omega) (by omega), inv2_11, ← inv2_15]
  case while1.inductive =>
    rw [show (σw1.loc "m" + 1).toNat = (σw1.loc "m").toNat + 1 by omega] at h
    exact runLength_lens_step (by omega) inv2_12 hc l h
  case while1.inductive =>
    rcases Int.lt_or_le (k + 1 : Int) (σw1.loc "m") with hlt | hge
    · exact inv2_13 k hlt
    · obtain rfl : k = (σw1.loc "m").toNat - 1 := by omega
      rw [show (σw1.loc "m").toNat - 1 + 1 = (σw1.loc "m").toNat by omega]
      exact inv2_14 (by omega)
  case while1.inductive =>
    rw [show (σw1.loc "m" + 1).toNat - 1 = (σw1.loc "m").toNat by omega]
    rcases guard2 with g | ⟨-, g⟩
    · omega
    · exact g
  case post =>
    change runLength_decode _ _ _ = _
    rw [inv1_9, List.take_of_length_le (by omega)]
  case post =>
    rw [List.getElem?_take, List.getElem?_take]
    simp only [show k < (σw1.loc "m").toNat by omega, show k + 1 < (σw1.loc "m").toNat by omega,
      ite_true]
    exact inv1_11 k (by omega)

theorem runLength_ok : LHL.Vcgen.ProgramProvable LHL.Bench.Textbook.RunLength.spec LHL.Bench.Textbook.RunLength.program :=
  .of_main runLength_vc
