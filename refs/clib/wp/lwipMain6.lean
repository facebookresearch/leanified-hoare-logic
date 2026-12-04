open LHL.WP LHL.Bench.ClibMain LHL.Bench.Clib.Lwip LHL.Bench.Clib.Lwip.TCB
  LHL.Bench.Clib.Lwip.IntermediateSpecs

theorem or_aligned (k a b : Nat) (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  rw [Nat.mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb]

theorem ifNeg {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem ifPos {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem writeBlock_length {M xs : List Int} {b : Int} (hfit : b.toNat + xs.length ≤ M.length) :
    (writeBlock M b xs).length = M.length := by
  simp only [writeBlock, List.length_append, List.length_take, List.length_drop]
  omega

theorem getD_writeBlock {M xs : List Int} {b : Int} (hfit : b.toNat + xs.length ≤ M.length)
    (a : Nat) : (writeBlock M b xs)[a]?.getD 0 =
      if b.toNat ≤ a ∧ a < b.toNat + xs.length then xs[a - b.toNat]?.getD 0 else M[a]?.getD 0 := by
  simp only [writeBlock, Lib.getD_append, Lib.getD_take, Lib.getD_drop, List.length_append,
    List.length_take]
  have hm : min b.toNat M.length = b.toNat := by omega
  rw [hm]
  by_cases h1 : a < b.toNat
  · simp [h1, show ¬ (b.toNat ≤ a) by omega]
    intro h; omega
  · by_cases h2 : a < b.toNat + xs.length
    · simp [h1, h2, show b.toNat ≤ a by omega]
    · simp [h2]
      rw [show b.toNat + xs.length + (a - (b.toNat + xs.length)) = a by omega]

theorem getD_writeBlock_out {M xs : List Int} {b : Int} (hfit : b.toNat + xs.length ≤ M.length)
    {a : Nat} (h : a < b.toNat ∨ b.toNat + xs.length ≤ a) :
    (writeBlock M b xs)[a]?.getD 0 = M[a]?.getD 0 := by
  rw [getD_writeBlock hfit, ifNeg (by omega)]

theorem decimal_text {b : Int} (lo : 0 ≤ b) (hi : b < 256) :
    (Ip4Model.decimal b).length ≤ 3 ∧ ∀ c ∈ Ip4Model.decimal b, 48 ≤ c ∧ c ≤ 57 := by
  unfold Ip4Model.decimal
  split
  · exact ⟨by simp, fun c hc => by simp at hc; omega⟩
  · split
    · exact ⟨by simp, fun c hc => by simp at hc; omega⟩
    · exact ⟨by simp, fun c hc => by simp at hc; omega⟩

theorem ip4Text_text (word : Int) :
    (Ip4Model.ip4Text word).length ≤ 15 ∧
      ∀ c ∈ Ip4Model.ip4Text word, (48 ≤ c ∧ c ≤ 57) ∨ c = 46 := by
  have h0 := (decimal_text (b := word % 256) (by omega) (by omega)).1
  have h1 := (decimal_text (b := word / 256 % 256) (by omega) (by omega)).1
  have h2 := (decimal_text (b := word / 65536 % 256) (by omega) (by omega)).1
  have h3 := (decimal_text (b := word / 16777216 % 256) (by omega) (by omega)).1
  have hlen : (Ip4Model.dotted word).length ≤ 16 := by
    simp only [Ip4Model.dotted, wordBytes, List.flatMap_cons, List.flatMap_nil,
      List.length_append, List.length_cons, List.length_nil]
    omega
  have hmem : ∀ c ∈ Ip4Model.dotted word, (48 ≤ c ∧ c ≤ 57) ∨ c = 46 := by
    intro c hc
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
    have range : 0 ≤ b ∧ b < 256 := by
      simp only [wordBytes, List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ((decimal_text range.1 range.2).2 c hc)
    · exact Or.inr (List.mem_singleton.mp hc)
  refine ⟨?_, fun c hc => hmem c (List.dropLast_subset _ hc)⟩
  unfold Ip4Model.ip4Text
  rw [List.length_dropLast]
  omega

theorem norm_eq (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal

theorem bt_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_add]

theorem bt_sub (w : Nat) (a b : Int) : BV.binaryTotal w .sub a b = (a - b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_sub]

theorem bt_mul (w : Nat) (a b : Int) : BV.binaryTotal w .mul a b = (a * b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_mul]

theorem bt_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_or]

theorem bt_and (w : Nat) (a b : Int) :
    BV.binaryTotal w .and a b = (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_and]

theorem bt_shl (w : Nat) (a b : Int) :
    BV.binaryTotal w .shl a b = a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_shl]

theorem rel_ult (w : Nat) (a b : Int) : BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) :=
  Lib.bvCmp_ult

theorem bt_or_disjoint (bits : Nat) (high low : Int) (hb : bits ≤ 32) (h0 : 0 ≤ high)
    (h1 : high < 2 ^ 32) (l0 : 0 ≤ low) (l1 : low < 2 ^ bits) (al : high % 2 ^ bits = 0) :
    BV.binaryTotal 32 .or high low = high + low := by
  have hp : (2 : Int) ^ bits ≤ 2 ^ 32 := by
    have : (2 : Nat) ^ bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hb
    exact_mod_cast this
  rw [bt_or, Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt l0 (by omega)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le l0
  simp only [Int.toNat_natCast]
  have l1' : m < 2 ^ bits := by exact_mod_cast l1
  have al' : n % 2 ^ bits = 0 := by exact_mod_cast al
  rw [or_aligned bits n m al' l1']
  push_cast; rfl

theorem bt_or_comm (x y : Int) : BV.binaryTotal 32 .or x y = BV.binaryTotal 32 .or y x := by
  rw [bt_or, bt_or, Nat.or_comm]

theorem norm8_small {c : Int} (h0 : 0 ≤ c) (h1 : c < 256) : BV.norm 8 c = c := by
  rw [norm_eq]; exact Int.emod_eq_of_lt h0 (by omega)

theorem digits_stop (base v : Int) (hb : base ≠ 16) {rest : List Int}
    (stop : rest = [] ∨ rest.headD 0 = 46) :
    Ip4Model.digits base v rest = (v, rest) := by
  rcases stop with h | h
  · subst h; simp [Ip4Model.digits]
  · cases rest with
    | nil => simp [Ip4Model.digits]
    | cons c l =>
      simp only [List.headD_cons] at h
      subst h
      have hd : isDigitB 46 = false := by decide
      simp [Ip4Model.digits, hd, hb]

theorem digits_step {v d : Int} {l : List Int} (hv : 0 ≤ v) (hd0 : 48 ≤ d) (hd1 : d ≤ 57)
    (hlt : v * 10 + (d - 48) < 2 ^ 32) :
    Ip4Model.digits 10 v (d :: l) = Ip4Model.digits 10 (v * 10 + (d - 48)) l := by
  have hdig : isDigitB d = true := by
    simp only [isDigitB, inRangeB, norm8_small (by omega : (0:Int) ≤ d) (by omega : d < 256),
      Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [Ip4Model.digits, hdig, ite_true]
  rw [ifNeg (show ¬ ((10:Int) = 8 ∧ _) by omega)]
  congr 1
  rw [bt_add, bt_mul, norm_eq]
  rw [Int.emod_eq_of_lt (by omega) (by omega : v * 10 < 2 ^ 32),
    Int.emod_eq_of_lt (by omega) (by omega : d - 48 < 2 ^ 32),
    Int.emod_eq_of_lt (by omega) hlt]

theorem part_decimal {b : Int} {rest : List Int} (byte : 0 ≤ b ∧ b < 256)
    (stop : rest = [] ∨ rest.headD 0 = 46) :
    Ip4Model.part (Ip4Model.decimal b ++ rest) = some (b, rest) := by
  obtain ⟨hb0, hb1⟩ := byte
  have hc1 : ¬ (rest.headD 0 = 120 ∨ rest.headD 0 = 88) := by
    rcases stop with h | h
    · subst h; simp
    · rw [h]; omega
  by_cases hz : b = 0
  · subst hz
    have hdig : isDigitB 48 = true := by decide
    have hdec : Ip4Model.decimal 0 = [48] := rfl
    simp only [hdec, Ip4Model.part, List.singleton_append, List.headD_cons,
      List.tail_cons]
    simp only [hdig, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true, ifNeg hc1, digits_stop 8 0 (by decide) stop]
  · have hpart : ∀ (d : Int) (l : List Int), 49 ≤ d → d ≤ 57 →
        Ip4Model.part (d :: l) = some (Ip4Model.digits 10 0 (d :: l)) := by
      intro d l h0 h1
      have hdig : isDigitB d = true := by
        simp only [isDigitB, inRangeB, norm8_small (by omega : (0:Int) ≤ d) (by omega : d < 256),
          Bool.and_eq_true, decide_eq_true_eq]
        omega
      have hne : ¬ d = 48 := by omega
      simp only [Ip4Model.part, List.headD_cons, hdig, Bool.not_true, Bool.false_eq_true,
        ite_false, hne]
    simp only [Ip4Model.decimal]
    by_cases h10 : b < 10
    · rw [ifPos h10, List.singleton_append, hpart _ _ (by omega) (by omega),
        digits_step (by omega) (by omega) (by omega) (by omega),
        digits_stop 10 _ (by decide) stop]
      congr 2; omega
    rw [ifNeg h10]
    by_cases h100 : b < 100
    · rw [ifPos h100]
      simp only [List.cons_append, List.nil_append]
      rw [hpart _ _ (by omega) (by omega),
        digits_step (by omega) (by omega) (by omega) (by omega),
        digits_step (by omega) (by omega) (by omega) (by omega),
        digits_stop 10 _ (by decide) stop]
      congr 2; omega
    · rw [ifNeg h100]
      simp only [List.cons_append, List.nil_append]
      rw [hpart _ _ (by omega) (by omega),
        digits_step (by omega) (by omega) (by omega) (by omega),
        digits_step (by omega) (by omega) (by omega) (by omega),
        digits_step (by omega) (by omega) (by omega) (by omega),
        digits_stop 10 _ (by decide) stop]
      congr 2; omega

theorem ip4Text_eq (word : Int) :
    Ip4Model.ip4Text word =
      Ip4Model.decimal (word % 256) ++ 46 ::
        (Ip4Model.decimal (word / 256 % 256) ++ 46 ::
          (Ip4Model.decimal (word / 65536 % 256) ++ 46 ::
            (Ip4Model.decimal (word / 16777216 % 256) ++ []))) := by
  simp only [Ip4Model.ip4Text, Ip4Model.dotted, wordBytes, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (by simp),
    List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (by simp),
    List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (by simp),
    List.dropLast_append_of_ne_nil (by simp)]
  simp

theorem partsLoop_ip4Text (word : Int) :
    Ip4Model.partsLoop 4 [] (Ip4Model.ip4Text word) =
      some ((wordBytes word).take 3, (wordBytes word).getD 3 0, []) := by
  have br : ∀ x : Int, 0 ≤ x % 256 ∧ x % 256 < 256 := fun x => by omega
  rw [ip4Text_eq]
  simp only [Ip4Model.partsLoop]
  rw [part_decimal (br _) (Or.inr rfl)]
  simp only [List.headD_cons, ite_true, List.tail_cons, List.length_nil]
  rw [part_decimal (br _) (Or.inr rfl)]
  simp only [List.headD_cons, ite_true, List.tail_cons]
  rw [part_decimal (br _) (Or.inr rfl)]
  simp only [List.headD_cons, ite_true, List.tail_cons]
  rw [part_decimal (br _) (Or.inl rfl)]
  simp [wordBytes]

theorem concoct_bytes {b0 b1 b2 b3 : Int} (h0 : 0 ≤ b0 ∧ b0 < 256) (h1 : 0 ≤ b1 ∧ b1 < 256)
    (h2 : 0 ≤ b2 ∧ b2 < 256) (h3 : 0 ≤ b3 ∧ b3 < 256) :
    Ip4Model.concoct [b0, b1, b2] b3 = some (b0 * 16777216 + b1 * 65536 + b2 * 256 + b3) := by
  have s24 : BV.binaryTotal 32 .shl b0 24 = b0 * 16777216 := by
    rw [bt_shl]; simp only [Int.reducePow, Int.reduceMod, Int.reduceToNat]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have s16 : BV.binaryTotal 32 .shl b1 16 = b1 * 65536 := by
    rw [bt_shl]; simp only [Int.reducePow, Int.reduceMod, Int.reduceToNat]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have s8 : BV.binaryTotal 32 .shl b2 8 = b2 * 256 := by
    rw [bt_shl]; simp only [Int.reducePow, Int.reduceMod, Int.reduceToNat]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have big : ∀ b : Int, 0 ≤ b → b < 256 → BV.relation 32 .ult 0xff b = false := by
    intro b hb0 hb1
    rw [rel_ult]
    simp only [decide_eq_false_iff_not, Int.reducePow]
    omega
  have e1 : BV.binaryTotal 32 .or (b0 * 16777216) (b1 * 65536) = b0 * 16777216 + b1 * 65536 :=
    bt_or_disjoint 24 _ _ (by decide) (by omega) (by simp only [Int.reducePow]; omega)
      (by omega) (by simp only [Int.reducePow]; omega) (by simp only [Int.reducePow]; omega)
  have e2 : BV.binaryTotal 32 .or (b0 * 16777216 + b1 * 65536) (b2 * 256)
      = b0 * 16777216 + b1 * 65536 + b2 * 256 :=
    bt_or_disjoint 16 _ _ (by decide) (by omega) (by simp only [Int.reducePow]; omega)
      (by omega) (by simp only [Int.reducePow]; omega) (by simp only [Int.reducePow]; omega)
  have e3 : BV.binaryTotal 32 .or (b0 * 16777216 + b1 * 65536 + b2 * 256) b3
      = b0 * 16777216 + b1 * 65536 + b2 * 256 + b3 :=
    bt_or_disjoint 8 _ _ (by decide) (by omega) (by simp only [Int.reducePow]; omega)
      (by omega) (by simp only [Int.reducePow]; omega) (by simp only [Int.reducePow]; omega)
  simp only [Ip4Model.concoct, List.length_cons, List.length_nil, List.getD_cons_zero,
    List.getD_cons_succ, big b3 h3.1 h3.2, big b0 h0.1 h0.2, big b1 h1.1 h1.2,
    big b2 h2.1 h2.2, Bool.or_false, Bool.false_eq_true, ite_false, s24, s16, s8, e1, e2]
  rw [bt_or_comm, e3]

theorem ip4_roundTrip {word : Int} (fits : FitsU32 word) :
    ∃ val, Ip4Model.ip4Aton (Ip4Model.ip4Text word) = some val ∧ htonl val = word := by
  obtain ⟨h0, h1⟩ := fits
  have hc := concoct_bytes (b0 := word % 256) (b1 := word / 256 % 256)
    (b2 := word / 65536 % 256) (b3 := word / 16777216 % 256) (by omega) (by omega) (by omega) (by omega)
  refine ⟨word % 256 * 16777216 + word / 256 % 256 * 65536 + word / 65536 % 256 * 256 +
    word / 16777216 % 256, ?_, ?_⟩
  · unfold Ip4Model.ip4Aton
    rw [partsLoop_ip4Text]
    simpa [wordBytes] using hc
  · have e0 : word % 256 = word - 256 * (word / 256) := by omega
    generalize word % 256 = a at *
    have e1 : word / 256 % 256 = word / 256 - 256 * (word / 65536) := by omega
    generalize word / 256 % 256 = b at *
    have e2 : word / 65536 % 256 = word / 65536 - 256 * (word / 16777216) := by omega
    generalize word / 65536 % 256 = c at *
    have e3 : word / 16777216 % 256 = word / 16777216 := by omega
    generalize word / 16777216 % 256 = d at *
    have ha : 0 ≤ a ∧ a < 256 := by omega
    have hb : 0 ≤ b ∧ b < 256 := by omega
    have hc' : 0 ≤ c ∧ c < 256 := by omega
    have hd : 0 ≤ d ∧ d < 256 := by omega
    have hw : word = a + b * 256 + c * 65536 + d * 16777216 := by omega
    subst hw
    clear e0 e1 e2 e3 hc h0 h1
    unfold htonl
    have q0 : (a * 16777216 + b * 65536 + c * 256 + d) / 16777216 % 256 = a := by omega
    have q1 : (a * 16777216 + b * 65536 + c * 256 + d) / 65536 % 256 = b := by omega
    have q2 : (a * 16777216 + b * 65536 + c * 256 + d) / 256 % 256 = c := by omega
    have q3 : (a * 16777216 + b * 65536 + c * 256 + d) % 256 = d := by omega
    rw [q0, q1, q2, q3]

theorem takeWhile_prefix (L T : List Int) (hT : ∀ x ∈ T, x ≠ 0) (hlen : T.length < L.length)
    (hL : ∀ i : Nat, i ≤ T.length → L[i]?.getD 0 = (T ++ [0])[i]?.getD 0) :
    L.takeWhile (· ≠ 0) = T := by
  have hsplit : L = T ++ (0 :: L.drop (T.length + 1)) := by
    apply Lib.ext_getD
    · simp; omega
    · intro i hi
      rw [Lib.getD_append]
      by_cases h1 : i < T.length
      · rw [ifPos h1, hL i (by omega), Lib.getD_append, ifPos h1]
      · rw [ifNeg h1]
        by_cases h2 : i = T.length
        · subst h2; rw [hL _ (by omega), Lib.getD_append, ifNeg (by omega)]; simp
        · rw [show i - T.length = (i - T.length - 1) + 1 by omega, Lib.getD_cons_succ, Lib.getD_drop]
          congr 2; omega
  rw [hsplit, List.takeWhile_append_of_pos (by simpa using hT)]
  simp

theorem textAt_written (γ : GlobalState) (C M T : List Int) (buf h : Int)
    (hmem : γ.arrs "mem" = C) (hagree : AgreeBelow C (writeBlock M buf (T ++ [0])) h)
    (hT : ∀ x ∈ T, x ≠ 0) (hb : 0 ≤ buf) (hfit : buf + T.length + 1 ≤ h) (hhM : h ≤ M.length) :
    textAt γ buf = T := by
  unfold textAt memory
  rw [hmem]
  apply takeWhile_prefix _ _ hT
  · rw [List.length_drop, hagree.1, writeBlock_length (by simp; omega)]; omega
  · intro i hi
    have ha := hagree.2 (buf.toNat + i) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at ha
    rw [Lib.getD_drop, ha, getD_writeBlock (by simp; omega), ifPos (by simp; omega)]
    congr 2; omega

namespace RT6

namespace Ip6Meaning

/-- The eight groups of the address whose cells are `words`. -/
def groupsOf (words : List Int) : List Int := (List.range 8).map (ip6Group words)

/-- Groups in hexadecimal, joined by colons. -/
def joinGroups (groups : List Int) : List Int :=
  List.intercalate [58] (groups.map Ip6Model.hexDigits)

/-- The start of the first run of two or more zero groups. -/
def firstRun (g : Nat → Int) : Option Nat :=
  (List.range 7).find? fun a => decide (g a = 0) && decide (g (a + 1) = 0)

/-- The end of the zero run that starts at `a`: the first nonzero group after `a`, or 8. -/
def runEnd (g : Nat → Int) (a : Nat) : Nat :=
  ((List.range 8).filter fun b => decide (a < b) && decide (g b ≠ 0)).headD 8

/-- The text of a non-mapped address by its shape. -/
def ip6Shape (words : List Int) : List Int :=
  let g := ip6Group words
  match firstRun g with
  | none => joinGroups ((List.range 8).map g)
  | some a =>
      joinGroups ((List.range a).map g) ++ [58, 58] ++
        joinGroups (((List.range 8).drop (runEnd g a)).map g)

/-- The cells after the blocks `blocks`. -/
def cellsOf (cells0 : List Int) (blocks : List Int) : List Int :=
  (List.range 4).map fun k =>
    if 2 * k + 1 < blocks.length then blocks.getD (2 * k) 0 * 65536 + blocks.getD (2 * k + 1) 0
    else if 2 * k < blocks.length then blocks.getD (2 * k) 0 * 65536
    else cells0.getD k 0

/-- The parse loop's state after storing `blocks`. -/
def blocksSt (cells0 : List Int) (zb : Int) (blocks : List Int) : Ip6Model.AtonSt :=
  ⟨(blocks.length / 2 : Nat), blocks.length, 0, zb, cellsOf cells0 blocks⟩

end Ip6Meaning

theorem and_low32 (n : Int) : BV.binaryTotal 32 .and n 1 = n % 2 := by
  rw [bt_and, (by decide : ((1 : Int) % (2 : Int) ^ 32).toNat = 1)]
  have h := Nat.and_two_pow_sub_one_eq_mod (n % 2 ^ 32).toNat 1
  simp only [Nat.pow_one, show 2 - 1 = 1 from rfl] at h
  rw [h]
  have h0 : 0 ≤ n % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  rw [Int.natCast_emod, Int.toNat_of_nonneg h0]
  push_cast
  exact Int.emod_emod_of_dvd n ⟨2147483648, by decide⟩

theorem htonl_bytes {a b c d : Int}
    (ha : 0 ≤ a ∧ a < 256) (hb : 0 ≤ b ∧ b < 256) (hc : 0 ≤ c ∧ c < 256)
    (hd : 0 ≤ d ∧ d < 256) :
    htonl (a + b * 256 + c * 65536 + d * 16777216)
      = d + c * 256 + b * 65536 + a * 16777216 := by
  have h3 : (a + b * 256 + c * 65536 + d * 16777216) / 16777216 % 256 = d := by omega
  have h2 : (a + b * 256 + c * 65536 + d * 16777216) / 65536 % 256 = c := by omega
  have h1 : (a + b * 256 + c * 65536 + d * 16777216) / 256 % 256 = b := by omega
  have h0 : (a + b * 256 + c * 65536 + d * 16777216) % 256 = a := by omega
  unfold htonl
  rw [h0, h1, h2, h3]

theorem htonl_htonl {n : Int} (fits : FitsU32 n) : htonl (htonl n) = n := by
  obtain ⟨lo, hi⟩ := fits
  have hn : n = n % 256 + n / 256 % 256 * 256 + n / 65536 % 256 * 65536
      + n / 16777216 % 256 * 16777216 := by omega
  rw [hn, htonl_bytes (by omega) (by omega) (by omega) (by omega),
    htonl_bytes (by omega) (by omega) (by omega) (by omega)]

theorem htonl_fits (n : Int) : FitsU32 (htonl n) := by
  unfold FitsU32 htonl
  have h1 := Int.emod_nonneg (n / 16777216) (by decide : (256:Int) ≠ 0)
  have h2 := Int.emod_nonneg (n / 65536) (by decide : (256:Int) ≠ 0)
  have h3 := Int.emod_nonneg (n / 256) (by decide : (256:Int) ≠ 0)
  have h4 := Int.emod_nonneg n (by decide : (256:Int) ≠ 0)
  have g1 := Int.emod_lt_of_pos (n / 16777216) (by decide : (0:Int) < 256)
  have g2 := Int.emod_lt_of_pos (n / 65536) (by decide : (0:Int) < 256)
  have g3 := Int.emod_lt_of_pos (n / 256) (by decide : (0:Int) < 256)
  have g4 := Int.emod_lt_of_pos n (by decide : (0:Int) < 256)
  constructor <;> omega

theorem byte_range (words : List Int) (i : Nat) :
    0 ≤ (words.flatMap wordBytes).getD i 0 ∧ (words.flatMap wordBytes).getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (words.flatMap wordBytes)[i]? with
  | none => simp
  | some b =>
    have hm : b ∈ words.flatMap wordBytes := List.mem_of_getElem? h
    rw [List.mem_flatMap] at hm
    obtain ⟨w, -, hb⟩ := hm
    simp only [wordBytes, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [Option.getD_some]
    rcases hb with rfl | rfl | rfl | rfl <;> omega

theorem group_range (words : List Int) (j : Nat) :
    0 ≤ ip6Group words j ∧ ip6Group words j < 65536 := by
  have h1 := byte_range words (2 * j)
  have h2 := byte_range words (2 * j + 1)
  simp only [ip6Group]
  omega

theorem firstRun_some {g : Nat → Int} {a : Nat} (run : Ip6Meaning.firstRun g = some a) :
    a < 7 ∧ g a = 0 ∧ g (a + 1) = 0 ∧ (∀ i < a, ¬ (g i = 0 ∧ g (i + 1) = 0)) ∧
      a + 2 ≤ Ip6Meaning.runEnd g a ∧ Ip6Meaning.runEnd g a ≤ 8 ∧
      (∀ i, a ≤ i → i < Ip6Meaning.runEnd g a → g i = 0) ∧
      (Ip6Meaning.runEnd g a < 8 → g (Ip6Meaning.runEnd g a) ≠ 0) := by
  unfold Ip6Meaning.firstRun at run
  rw [List.find?_range_eq_some] at run
  obtain ⟨hp, ha, hbefore⟩ := run
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  simp only [List.mem_range] at ha
  have hfirst : ∀ i < a, ¬ (g i = 0 ∧ g (i + 1) = 0) := by
    intro i hi h
    have := hbefore i hi
    simp [h.1, h.2] at this
  unfold Ip6Meaning.runEnd
  rw [List.headD_eq_head?_getD, List.head?_filter]
  cases hf : (List.range 8).find? (fun b => decide (a < b) && decide (g b ≠ 0)) with
  | none =>
    rw [List.find?_range_eq_none] at hf
    simp only [Option.getD_none]
    refine ⟨ha, hp.1, hp.2, hfirst, by omega, Nat.le_refl _, ?_, by omega⟩
    intro i hai hi
    have := hf i hi
    refine Classical.byContradiction fun hne => ?_
    have hai' : a < i := by
      refine Nat.lt_of_le_of_ne hai fun h => ?_
      subst h; exact hne hp.1
    simp [hne, hai'] at this
  | some b =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨hb, hb8, hbb⟩ := hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [List.mem_range] at hb8
    simp only [Option.getD_some]
    have hz : ∀ i, a ≤ i → i < b → g i = 0 := by
      intro i hai hib
      by_cases hia : i = a
      · subst hia; exact hp.1
      · have := hbb i hib
        refine Classical.byContradiction fun hne => ?_
        have hai' : a < i := by omega
        simp [hne, hai'] at this
    have hb2 : a + 2 ≤ b := by
      refine Classical.byContradiction fun hlt => ?_
      have : b = a + 1 := by omega
      subst this
      exact hb.2 hp.2
    exact ⟨ha, hp.1, hp.2, hfirst, hb2, by omega, hz, fun _ => hb.2⟩

theorem firstRun_none {g : Nat → Int} (noRun : Ip6Meaning.firstRun g = none) :
    ∀ a < 7, ¬ (g a = 0 ∧ g (a + 1) = 0) := by
  intro a ha h
  unfold Ip6Meaning.firstRun at noRun
  have := List.find?_eq_none.mp noRun a (List.mem_range.mpr ha)
  simp [h.1, h.2] at this

theorem xchar_ok {x : Int} (h0 : 0 ≤ x) (h1 : x < 16) :
    Ip6Model.xchar x ≠ 0 ∧ Ip6Model.xchar x ≠ 58 ∧ isXDigitB (Ip6Model.xchar x) = true := by
  unfold Ip6Model.xchar isXDigitB isDigitB inRangeB
  simp only [norm_eq]
  split <;> refine ⟨by omega, by omega, ?_⟩ <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] <;> omega

theorem hexDigits_chars {v : Int} (range : 0 ≤ v ∧ v < 65536) :
    Ip6Model.hexDigits v ≠ [] ∧ (Ip6Model.hexDigits v).length ≤ 4 ∧
      ∀ c ∈ Ip6Model.hexDigits v, c ≠ 0 ∧ c ≠ 58 ∧ isXDigitB c = true := by
  obtain ⟨h0, h1⟩ := range
  refine ⟨?_, ?_, ?_⟩
  · unfold Ip6Model.hexDigits; simp
  · unfold Ip6Model.hexDigits
    split <;> split <;> split <;> simp <;> omega
  · intro c hc
    unfold Ip6Model.hexDigits at hc
    simp only [List.mem_append] at hc
    rcases hc with ((hc | hc) | hc) | hc <;>
      (try split at hc) <;> simp at hc <;> subst hc <;> exact xchar_ok (by omega) (by omega)

theorem countColons_hex_gen {text : List Int}
    (chars : ∀ c ∈ text, c = 58 ∨ isXDigitB c = true) :
    ∀ zb : Int, (text.count 58 : Int) ≤ zb → zb ≤ 8 →
      Ip6Model.countColons zb text = some (zb - (text.count 58 : Int), 0) := by
  induction text with
  | nil => intro zb _ _; simp [Ip6Model.countColons]
  | cons c rest ih =>
    intro zb hle hzb
    have ih' := ih (fun d hd => chars d (List.mem_cons_of_mem _ hd))
    rcases chars c (List.mem_cons_self) with h | h
    · subst h
      simp only [List.count_cons_self] at hle ⊢
      rw [Ip6Model.countColons, ifPos rfl, bt_sub]
      have : (zb - 1) % 2 ^ 32 = zb - 1 := by
        apply Int.emod_eq_of_lt <;> push_cast at hle <;> omega
      rw [this, ih' (zb - 1) (by push_cast at hle; omega) (by omega)]
      congr 2; push_cast; omega
    · have h58 : c ≠ 58 := by rintro rfl; revert h; decide
      have h46 : c ≠ 46 := by rintro rfl; revert h; decide
      have hc : List.count 58 (c :: rest) = List.count 58 rest := by
        simp [h58]
      rw [hc] at hle ⊢
      rw [Ip6Model.countColons, ifNeg h58, ifNeg h46, ifPos h]
      exact ih' zb hle hzb

theorem countColons_hex {text : List Int} (chars : ∀ c ∈ text, c = 58 ∨ isXDigitB c = true)
    (colons : text.count 58 ≤ 8) :
    Ip6Model.countColons 8 text = some (8 - (text.count 58 : Int), 0) :=
  countColons_hex_gen chars 8 (by omega) (Int.le_refl _)

theorem joinGroups_chars {groups : List Int} (range : ∀ g ∈ groups, 0 ≤ g ∧ g < 65536) :
    (∀ c ∈ Ip6Meaning.joinGroups groups, c = 58 ∨ isXDigitB c = true) ∧
      (Ip6Meaning.joinGroups groups).count 58 = groups.length - 1 := by
  unfold Ip6Meaning.joinGroups
  induction groups with
  | nil => simp
  | cons g rest ih =>
    have hg := hexDigits_chars (range g (by simp))
    have ih := ih (fun x hx => range x (by simp [hx]))
    have h58 : (Ip6Model.hexDigits g).count 58 = 0 :=
      List.count_eq_zero.mpr (fun h => (hg.2.2 _ h).2.1 rfl)
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.intercalate_singleton, List.length_cons,
        List.length_nil]
      exact ⟨fun c hc => Or.inr (hg.2.2 c hc).2.2, h58⟩
    | cons h t =>
      simp only [List.map_cons, List.intercalate_cons_cons, List.length_cons] at ih ⊢
      refine ⟨?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · rcases List.mem_append.mp hc with hc | hc
          · exact Or.inr (hg.2.2 c hc).2.2
          · exact Or.inl (List.mem_singleton.mp hc)
        · exact ih.1 c hc
      · simp only [List.count_append, h58, ih.2]
        simp; omega

theorem intercalate_append_singleton (s x : List Int) :
    ∀ (L : List (List Int)), L ≠ [] → List.intercalate s (L ++ [x]) = List.intercalate s L ++ s ++ x
  | [], h => absurd rfl h
  | [y], _ => by simp
  | y :: z :: zs, _ => by
    have ih := intercalate_append_singleton s x (z :: zs) (by simp)
    simp only [List.cons_append, List.intercalate_cons_cons] at ih ⊢
    rw [ih]; simp

theorem joinGroups_cons (x : Int) :
    ∀ (xs : List Int), Ip6Meaning.joinGroups (x :: xs) =
      Ip6Model.hexDigits x ++ xs.flatMap (fun y => 58 :: Ip6Model.hexDigits y)
  | [] => by simp [Ip6Meaning.joinGroups]
  | y :: ys => by
    have ih := joinGroups_cons y ys
    simp only [Ip6Meaning.joinGroups, List.map_cons, List.intercalate_cons_cons] at ih ⊢
    rw [ih]; simp

/-- The first `n` groups joined by colons. -/
def jg (g : Nat → Int) (n : Nat) : List Int :=
  Ip6Meaning.joinGroups ((List.range n).map g)

theorem jg_zero (g : Nat → Int) : jg g 0 = [] := by
  simp [jg, Ip6Meaning.joinGroups]

theorem jg_succ (g : Nat → Int) (n : Nat) :
    jg g (n + 1) = jg g n ++ (if 0 < n then [58] else []) ++ Ip6Model.hexDigits (g n) := by
  unfold jg Ip6Meaning.joinGroups
  rw [List.range_succ, List.map_append, List.map_append]
  cases n with
  | zero => simp
  | succ m =>
    simp only [List.map_cons, List.map_nil, ifPos (Nat.succ_pos m)]
    rw [intercalate_append_singleton]
    simp [List.range_succ]

theorem blocksFrom_step {g : Nat → Int} {k j : Nat} {st st' : Ip6Model.NtoaSt}
    (h : Ip6Model.block g j st = .inl st') :
    Ip6Model.blocksFrom g (k + 1) j st = Ip6Model.blocksFrom g k (j + 1) st' := by
  simp [Ip6Model.blocksFrom, h]

theorem pre_phase {g : Nat → Int} {a : Nat} (ha : a ≤ 8)
    (hno : ∀ i < a, g i ≠ 0 ∨ g (i + 1) ≠ 0) :
    ∀ d j, j + d = a →
      Ip6Model.blocksFrom g (8 - j) j ⟨jg g j, 0⟩ = Ip6Model.blocksFrom g (8 - a) a ⟨jg g a, 0⟩
  | 0, j, h => by subst h; rfl
  | d + 1, j, h => by
    have hj : j < a := by omega
    have h8 : 8 - j = (8 - (j + 1)) + 1 := by omega
    have hb : Ip6Model.block g j ⟨jg g j, 0⟩ = .inl ⟨jg g (j + 1), 0⟩ := by
      rw [jg_succ]
      unfold Ip6Model.block
      by_cases hz : g j = 0
      · have hn : g (j + 1) ≠ 0 := by
          rcases hno j hj with h' | h'
          · exact absurd hz h'
          · exact h'
        simp [hz, hn]
      · simp [hz]
    rw [h8, blocksFrom_step hb]
    exact pre_phase ha hno d (j + 1) (by omega)

theorem run_phase {g : Nat → Int} {e : Nat} (he : e ≤ 7) (o : List Int) :
    ∀ d j, j + d = e → (∀ i, j ≤ i → i < e → g i = 0) →
      Ip6Model.blocksFrom g (8 - j) j ⟨o, 1⟩ = Ip6Model.blocksFrom g (8 - e) e ⟨o, 1⟩
  | 0, j, h, _ => by subst h; rfl
  | d + 1, j, h, hz => by
    have h8 : 8 - j = (8 - (j + 1)) + 1 := by omega
    have hb : Ip6Model.block g j ⟨o, 1⟩ = .inl ⟨o, 1⟩ := by
      have hgz : g j = 0 := hz j (Nat.le_refl _) (by omega)
      have hj7 : j ≠ 7 := by omega
      unfold Ip6Model.block
      simp [hgz, hj7]
    rw [h8, blocksFrom_step hb]
    exact run_phase he o d (j + 1) (by omega) (fun i hi hie => hz i (by omega) hie)

theorem post_phase (g : Nat → Int) :
    ∀ k j (o : List Int), 0 < j →
      Ip6Model.blocksFrom g k j ⟨o, 2⟩ =
        o ++ (List.range' j k).flatMap (fun i => 58 :: Ip6Model.hexDigits (g i))
  | 0, j, o, _ => by simp [Ip6Model.blocksFrom]
  | k + 1, j, o, hj => by
    have hb : Ip6Model.block g j ⟨o, 2⟩ = .inl ⟨o ++ [58] ++ Ip6Model.hexDigits (g j), 2⟩ := by
      unfold Ip6Model.block
      by_cases hz : g j = 0 <;> simp [hz, hj]
    rw [blocksFrom_step hb, post_phase g k (j + 1) _ (by omega), List.range'_succ]
    simp

theorem shape_of (g : Nat → Int)
    (notPast : ¬ (g 7 = 0 ∧ ∀ j < 7, ¬ (g j = 0 ∧ g (j + 1) = 0))) :
    Ip6Model.blocksFrom g 8 0 ⟨[], 0⟩ =
      (match Ip6Meaning.firstRun g with
        | none => Ip6Meaning.joinGroups ((List.range 8).map g)
        | some a =>
            Ip6Meaning.joinGroups ((List.range a).map g) ++ [58, 58] ++
              Ip6Meaning.joinGroups (((List.range 8).drop (Ip6Meaning.runEnd g a)).map g)) := by
  cases hrun : Ip6Meaning.firstRun g with
  | none =>
    have hnone := firstRun_none hrun
    have h7 : g 7 ≠ 0 := fun h => notPast ⟨h, hnone⟩
    have hno : ∀ i < 8, g i ≠ 0 ∨ g (i + 1) ≠ 0 := by
      intro i hi
      by_cases hi7 : i = 7
      · subst hi7; exact Or.inl h7
      · by_cases hz : g i = 0
        · exact Or.inr fun h => hnone i (by omega) ⟨hz, h⟩
        · exact Or.inl hz
    have := pre_phase (Nat.le_refl 8) hno 8 0 rfl
    rw [jg_zero] at this
    simp only [this]
    rfl
  | some a =>
    obtain ⟨ha7, hga, hga1, hbefore, hae, he8, hzero, hnz⟩ := firstRun_some hrun
    have hno : ∀ i < a, g i ≠ 0 ∨ g (i + 1) ≠ 0 := by
      intro i hi
      by_cases hz : g i = 0
      · exact Or.inr fun h => hbefore i hi ⟨hz, h⟩
      · exact Or.inl hz
    have h1 := pre_phase (by omega) hno a 0 (by omega)
    rw [jg_zero] at h1
    simp only [h1]
    have hba : Ip6Model.block g a ⟨jg g a, 0⟩ = .inl ⟨jg g a ++ [58], 1⟩ := by
      unfold Ip6Model.block
      simp [hga, hga1]
    have h8a : 8 - a = (8 - (a + 1)) + 1 := by omega
    rw [h8a, blocksFrom_step hba]
    generalize hE : Ip6Meaning.runEnd g a = e at hae he8 hzero hnz
    by_cases he : e < 8
    · have h2 := run_phase (g := g) (by omega) (jg g a ++ [58]) (e - (a + 1)) (a + 1) (by omega)
        (fun i hi hie => hzero i (by omega) hie)
      rw [h2]
      have hge := hnz he
      have hbe : Ip6Model.block g e ⟨jg g a ++ [58], 1⟩ =
          .inl ⟨jg g a ++ [58] ++ [58] ++ Ip6Model.hexDigits (g e), 2⟩ := by
        unfold Ip6Model.block
        have : 0 < e := by omega
        simp [hge, this]
      have h8e : 8 - e = (8 - (e + 1)) + 1 := by omega
      rw [h8e, blocksFrom_step hbe, post_phase g _ _ _ (by omega)]
      rw [show (List.range 8).drop e = List.range' e (8 - e) by
          rw [List.range_eq_range', List.drop_range']; simp,
        h8e, List.range'_succ, List.map_cons, joinGroups_cons]
      simp [jg, List.flatMap_map]
    · have he' : e = 8 := by omega
      subst he'
      have h2 := run_phase (g := g) (Nat.le_refl 7) (jg g a ++ [58]) (7 - (a + 1)) (a + 1)
        (by omega) (fun i hi hie => hzero i (by omega) (by omega))
      rw [h2]
      have hg7 : g 7 = 0 := hzero 7 (by omega) (by omega)
      rw [List.drop_eq_nil_of_le (by simp)]
      simp [Ip6Model.blocksFrom, Ip6Model.block, hg7, jg, Ip6Meaning.joinGroups]

theorem blocks_shape {words : List Int} (notPast : ¬ NtoaReadsPastAddress words) :
    Ip6Model.blocksFrom (ip6Group words) 8 0 ⟨[], 0⟩ = Ip6Meaning.ip6Shape words :=
  shape_of (ip6Group words) notPast

theorem parse_xdigits {check : Int} {st : Ip6Model.AtonSt} {digits rest : List Int}
    (chars : ∀ c ∈ digits, c ≠ 58 ∧ isXDigitB c = true) :
    Ip6Model.parse check st (digits ++ rest) =
      Ip6Model.parse check (digits.foldl Ip6Model.addDigit st) rest := by
  induction digits generalizing st with
  | nil => rfl
  | cons c ds ih =>
      obtain ⟨h58, hx⟩ := chars c (List.mem_cons_self ..)
      rw [List.cons_append, Ip6Model.parse, ifNeg h58, ifPos hx, List.foldl_cons]
      exact ih (fun c' hc' => chars c' (List.mem_cons_of_mem _ hc'))

theorem addDigit_xchar (st : Ip6Model.AtonSt) {x : Int} (h0 : 0 ≤ x) (h1 : x < 16) :
    Ip6Model.addDigit st (Ip6Model.xchar x) = { st with cbv := (st.cbv * 16 + x) % 2 ^ 32 } := by
  have h32 : (2 : Int) ^ 32 = 4294967296 := rfl
  have hd : (if isDigitB (Ip6Model.xchar x) then BV.norm 32 (Ip6Model.xchar x - 48)
      else if isLowerB (Ip6Model.xchar x) then BV.norm 32 (10 + (Ip6Model.xchar x - 97))
      else BV.norm 32 (10 + (Ip6Model.xchar x - 65))) = x := by
    unfold Ip6Model.xchar isDigitB isLowerB inRangeB
    simp only [norm_eq]
    split
    · have : (48 + x) % 2 ^ 8 = 48 + x := Int.emod_eq_of_lt (by omega) (by omega)
      rw [this]; simp only [show decide (48 ≤ 48 + x) = true by simp; omega,
        show decide (48 + x ≤ 57) = true by simp; omega, Bool.and_self, ite_true]
      rw [h32]; omega
    · have : (55 + x) % 2 ^ 8 = 55 + x := Int.emod_eq_of_lt (by omega) (by omega)
      rw [this]; simp only [show decide (55 + x ≤ 57) = false by simp; omega,
        show decide (97 ≤ 55 + x) = false by simp; omega, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ite_false]
      rw [h32]; omega
  unfold Ip6Model.addDigit
  simp only [hd, bt_add, bt_shl]
  congr 1
  have : ((4 : Int) % 2 ^ 32).toNat = 4 := by decide
  rw [this]
  rw [h32]; omega

theorem addDigits_hex {st : Ip6Model.AtonSt} {v : Int} (range : 0 ≤ v ∧ v < 65536)
    (empty : st.cbv = 0) :
    (Ip6Model.hexDigits v).foldl Ip6Model.addDigit st = { st with cbv := v } := by
  obtain ⟨h0, h1⟩ := range
  unfold Ip6Model.hexDigits
  split <;> split <;> split <;>
    simp only [List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil] <;>
    simp only [addDigit_xchar _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)), empty] <;>
    congr 1 <;> omega

theorem parse_colon {st : Ip6Model.AtonSt} {rest : List Int}
    (index : 0 ≤ (Ip6Model.afterColon st).cbi ∧ (Ip6Model.afterColon st).cbi ≤ 7)
    (single : rest.headD 0 ≠ 58) :
    Ip6Model.parse 0 st (58 :: rest) = Ip6Model.parse 0 { Ip6Model.afterColon st with cbv := 0 } rest := by
  have hult : BV.relation 32 .ult 7 (Ip6Model.afterColon st).cbi = false := by
    rw [rel_ult]
    have h : (Ip6Model.afterColon st).cbi % 2 ^ 32 = (Ip6Model.afterColon st).cbi :=
      Int.emod_eq_of_lt index.1 (by omega)
    rw [h]
    simp only [decide_eq_false_iff_not]
    omega
  cases rest with
  | nil =>
    rw [Ip6Model.parse.eq_2]
    simp [hult]
  | cons c2 rest2 =>
    simp only [List.headD_cons] at single
    rw [Ip6Model.parse.eq_2]
    simp [hult, single]

theorem shl_16 {v : Int} (h : 0 ≤ v ∧ v < 65536) :
    BV.binaryTotal 32 .shl v 16 = v * 65536 := by
  rw [bt_shl]
  have : ((16 : Int) % 2 ^ 32).toNat = 16 := by decide
  rw [this]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem or_low {b v : Int} (hb : 0 ≤ b ∧ b < 65536) (hv : 0 ≤ v ∧ v < 65536) :
    BV.binaryTotal 32 .or (b * 65536) v = b * 65536 + v :=
  bt_or_disjoint 16 _ _ (by decide) (by omega) (show b * 65536 < 2 ^ 32 by omega)
    (by omega) (show v < 2 ^ 16 by omega) (by simp)

theorem storeBlock_blocks {cells0 blocks : List Int} {zb v : Int}
    (range : ∀ b ∈ blocks ++ [v], 0 ≤ b ∧ b < 65536) (count : blocks.length < 8)
    (cells : cells0.length = 4) :
    (Ip6Model.storeBlock { Ip6Meaning.blocksSt cells0 zb blocks with cbv := v }).cells =
        Ip6Meaning.cellsOf cells0 (blocks ++ [v]) ∧
      (Ip6Model.storeBlock { Ip6Meaning.blocksSt cells0 zb blocks with cbv := v }).cbi =
        blocks.length := by
  match cells0, cells with
  | [c0, c1, c2, c3], _ =>
  have hv := range v (by simp)
  rcases blocks with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [Ip6Model.storeBlock, Ip6Meaning.blocksSt, Ip6Meaning.cellsOf, and_low32, shl_16 hv,
      List.range_succ]
  · simp [Ip6Model.storeBlock, Ip6Meaning.blocksSt, Ip6Meaning.cellsOf, and_low32,
      List.range_succ, or_low (range b0 (by simp)) hv]
  · simp [Ip6Model.storeBlock, Ip6Meaning.blocksSt, Ip6Meaning.cellsOf, and_low32, shl_16 hv,
      List.range_succ]
  · simp [Ip6Model.storeBlock, Ip6Meaning.blocksSt, Ip6Meaning.cellsOf, and_low32,
      List.range_succ, or_low (range b2 (by simp)) hv]
  · simp [Ip6Model.storeBlock, Ip6Meaning.blocksSt, Ip6Meaning.cellsOf, and_low32, shl_16 hv,
      List.range_succ]
  · simp [Ip6Model.storeBlock, Ip6Meaning.blocksSt, Ip6Meaning.cellsOf, and_low32,
      List.range_succ, or_low (range b4 (by simp)) hv]
  · simp [Ip6Model.storeBlock, Ip6Meaning.blocksSt, Ip6Meaning.cellsOf, and_low32, shl_16 hv,
      List.range_succ]
  · simp [Ip6Model.storeBlock, Ip6Meaning.blocksSt, Ip6Meaning.cellsOf, and_low32,
      List.range_succ, or_low (range b6 (by simp)) hv]
  · simp at count; omega

theorem storeBlock_frame (st : Ip6Model.AtonSt) :
    (Ip6Model.storeBlock st).zeroBlocks = st.zeroBlocks ∧
      (Ip6Model.storeBlock st).addrIndex =
        if BV.binaryTotal 32 .and st.cbi 1 ≠ 0 then BV.binaryTotal 32 .add st.addrIndex 1
        else st.addrIndex := by
  unfold Ip6Model.storeBlock
  split <;> simp_all

theorem afterColon_blocks {cells0 blocks : List Int} {zb v : Int}
    (range : ∀ b ∈ blocks ++ [v], 0 ≤ b ∧ b < 65536) (count : blocks.length < 8)
    (cells : cells0.length = 4) :
    { Ip6Model.afterColon { Ip6Meaning.blocksSt cells0 zb blocks with cbv := v } with cbv := 0 } =
      Ip6Meaning.blocksSt cells0 zb (blocks ++ [v]) := by
  obtain ⟨hc, hi⟩ := storeBlock_blocks (zb := zb) range count cells
  have e : { Ip6Meaning.blocksSt cells0 zb blocks with cbv := v } =
      (⟨(blocks.length / 2 : Nat), blocks.length, v, zb, Ip6Meaning.cellsOf cells0 blocks⟩ :
        Ip6Model.AtonSt) := rfl
  rw [e] at hc hi ⊢
  have hand : BV.binaryTotal 32 .and (blocks.length : Int) 1 = (blocks.length : Int) % 2 :=
    and_low32 _
  obtain ⟨hz, ha⟩ := storeBlock_frame
    (⟨(blocks.length / 2 : Nat), blocks.length, v, zb, Ip6Meaning.cellsOf cells0 blocks⟩ :
      Ip6Model.AtonSt)
  simp only [hand] at hz ha
  have ha' : (Ip6Model.storeBlock
      (⟨(blocks.length / 2 : Nat), blocks.length, v, zb, Ip6Meaning.cellsOf cells0 blocks⟩ :
        Ip6Model.AtonSt)).addrIndex = (((blocks.length + 1) / 2 : Nat) : Int) := by
    rw [ha]
    by_cases h : (blocks.length : Int) % 2 ≠ 0
    · rw [ifPos h, bt_add, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · rw [ifNeg h]
      omega
  simp only [Ip6Model.afterColon]
  rw [ha', hi, hz, hc, bt_add]
  simp only [Ip6Meaning.blocksSt, List.length_append, List.length_singleton]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem parse_groups {cells0 blocks groups rest : List Int} {zb : Int}
    (range : ∀ b ∈ blocks ++ groups, 0 ≤ b ∧ b < 65536) (cells : cells0.length = 4)
    (nonempty : groups ≠ []) (count : blocks.length + groups.length ≤ 8) :
    Ip6Model.parse 0 (Ip6Meaning.blocksSt cells0 zb blocks) (Ip6Meaning.joinGroups groups ++ rest) =
      Ip6Model.parse 0
        { Ip6Meaning.blocksSt cells0 zb (blocks ++ groups.dropLast) with
          cbv := groups.getLast nonempty } rest := by
  induction groups generalizing blocks with
  | nil => exact absurd rfl nonempty
  | cons g gs ih =>
    have hg := range g (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨_, _, hch⟩ := hexDigits_chars hg
    have chars : ∀ c ∈ Ip6Model.hexDigits g, c ≠ 58 ∧ isXDigitB c = true :=
      fun c hc => ⟨(hch c hc).2.1, (hch c hc).2.2⟩
    cases gs with
    | nil =>
      have hj : Ip6Meaning.joinGroups [g] = Ip6Model.hexDigits g := by
        simp [Ip6Meaning.joinGroups]
      rw [hj, parse_xdigits chars, addDigits_hex hg rfl]
      simp
    | cons g2 gs =>
      have hj : Ip6Meaning.joinGroups (g :: g2 :: gs) =
          Ip6Model.hexDigits g ++ 58 :: Ip6Meaning.joinGroups (g2 :: gs) := by
        simp [Ip6Meaning.joinGroups, List.intercalate_cons_cons]
      have hg2 := range g2 (List.mem_append_right _ (by simp))
      obtain ⟨hne2, _, hch2⟩ := hexDigits_chars hg2
      have hlen : blocks.length < 8 := by simp at count; omega
      have hrange : ∀ b ∈ blocks ++ [g], 0 ≤ b ∧ b < 65536 := by
        intro b hb
        apply range
        simp at hb ⊢
        rcases hb with hb | hb
        · exact Or.inl hb
        · exact Or.inr (Or.inl hb)
      have hac := afterColon_blocks (zb := zb) hrange hlen cells
      rw [hj, List.append_assoc, parse_xdigits chars, addDigits_hex hg rfl, List.cons_append]
      rw [parse_colon]
      · rw [hac]
        have ih' := ih (blocks := blocks ++ [g]) ?_ (by simp) ?_
        · rw [ih']
          simp
        · intro b hb; apply range; simp at hb ⊢; omega
        · simp at count ⊢; omega
      · have := congrArg Ip6Model.AtonSt.cbi hac
        simp only [Ip6Meaning.blocksSt] at this ⊢
        simp only [List.length_cons] at count
        rw [this]
        simp only [List.length_append, List.length_singleton]
        constructor <;> push_cast <;> omega
      · obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne2
        have hj2 : Ip6Meaning.joinGroups (g2 :: gs) = Ip6Model.hexDigits g2 ++
            (Ip6Meaning.joinGroups (g2 :: gs)).drop (Ip6Model.hexDigits g2).length := by
          cases gs <;> simp [Ip6Meaning.joinGroups, List.intercalate_cons_cons]
        rw [hj2, hcs]
        have := (hch2 c (by simp [hcs])).2.1
        simpa using this

theorem htonl_cell (a : Int) (fits : FitsU32 a) :
    htonl ((a % 256 * 256 + a / 256 % 256) * 65536 +
      (a / 65536 % 256 * 256 + a / 16777216 % 256)) = a := by
  obtain ⟨lo, hi⟩ := fits
  generalize h0 : a % 256 = b0 at *
  generalize h1 : a / 256 % 256 = b1 at *
  generalize h2 : a / 65536 % 256 = b2 at *
  generalize h3 : a / 16777216 % 256 = b3 at *
  have ha : a = b0 + b1 * 256 + b2 * 65536 + b3 * 16777216 := by omega
  have r0 : 0 ≤ b0 ∧ b0 < 256 := by omega
  have r1 : 0 ≤ b1 ∧ b1 < 256 := by omega
  have r2 : 0 ≤ b2 ∧ b2 < 256 := by omega
  have r3 : 0 ≤ b3 ∧ b3 < 256 := by omega
  have hc : (b0 * 256 + b1) * 65536 + (b2 * 256 + b3) =
      b3 + b2 * 256 + b1 * 65536 + b0 * 16777216 := by omega
  rw [hc, ha]
  clear h0 h1 h2 h3 ha hc lo hi
  unfold htonl
  have q0 : (b3 + b2 * 256 + b1 * 65536 + b0 * 16777216) / 16777216 % 256 = b0 := by omega
  have q1 : (b3 + b2 * 256 + b1 * 65536 + b0 * 16777216) / 65536 % 256 = b1 := by omega
  have q2 : (b3 + b2 * 256 + b1 * 65536 + b0 * 16777216) / 256 % 256 = b2 := by omega
  have q3 : (b3 + b2 * 256 + b1 * 65536 + b0 * 16777216) % 256 = b3 := by omega
  rw [q0, q1, q2, q3]

theorem cellsOf_groups {words cells0 : List Int} (length : words.length = 4)
    (fits : ∀ w ∈ words, FitsU32 w) :
    (Ip6Meaning.cellsOf cells0 (Ip6Meaning.groupsOf words)).map htonl = words := by
  match words, length with
  | [a, b, c, d], _ =>
    have ha := fits a (by simp)
    have hb := fits b (by simp)
    have hc := fits c (by simp)
    have hd := fits d (by simp)
    simp [Ip6Meaning.cellsOf, Ip6Meaning.groupsOf, ip6Group, wordBytes, List.range_succ,
      htonl_cell a ha, htonl_cell b hb, htonl_cell c hc, htonl_cell d hd]

theorem cellsOf_nil {cells0 : List Int} (cells : cells0.length = 4) :
    Ip6Meaning.cellsOf cells0 [] = cells0 := by
  match cells0, cells with
  | [a, b, c, d], _ => rfl

theorem roundTrip_full {words cells0 : List Int} (length : words.length = 4)
    (fits : ∀ w ∈ words, FitsU32 w) (cells : cells0.length = 4)
    (noRun : Ip6Meaning.firstRun (ip6Group words) = none) :
    Ip6Model.ip6Aton (Ip6Meaning.ip6Shape words) cells0 = (1, words) := by
  obtain ⟨G, hG⟩ : ∃ G, G = Ip6Meaning.groupsOf words := ⟨_, rfl⟩
  have hshape : Ip6Meaning.ip6Shape words = Ip6Meaning.joinGroups G := by
    simp only [Ip6Meaning.ip6Shape, noRun, hG, Ip6Meaning.groupsOf]
  have hlen : G.length = 8 := by simp [hG, Ip6Meaning.groupsOf]
  have hrange : ∀ g ∈ G, 0 ≤ g ∧ g < 65536 := by
    intro g hg
    simp only [hG, Ip6Meaning.groupsOf, List.mem_map] at hg
    obtain ⟨j, -, rfl⟩ := hg
    exact group_range words j
  have hne : G ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨hchars, hcount⟩ := joinGroups_chars hrange
  have hcc := countColons_hex hchars (by omega)
  rw [hcount, hlen] at hcc
  have hst : (⟨0, 0, 0, 1, cells0⟩ : Ip6Model.AtonSt) = Ip6Meaning.blocksSt cells0 1 [] := by
    simp [Ip6Meaning.blocksSt, cellsOf_nil cells]
  have hp := parse_groups (cells0 := cells0) (blocks := []) (rest := []) (zb := 1)
    (by simpa using hrange) cells hne (by simp [hlen])
  have hdl : G.dropLast ++ [G.getLast hne] = G := List.dropLast_concat_getLast hne
  have hsb := storeBlock_blocks (cells0 := cells0) (blocks := G.dropLast) (zb := 1)
    (v := G.getLast hne) (by rw [hdl]; exact hrange) (by simp [hlen]) cells
  rw [hdl] at hsb
  rw [hshape, Ip6Model.ip6Aton, hcc]
  simp only [show (8 : Int) - ((8 - 1 : Nat) : Int) = 1 by decide]
  rw [hst, ← List.append_nil (Ip6Meaning.joinGroups G), hp]
  rw [List.nil_append, Ip6Model.parse]
  simp only [Bool.false_eq_true, ite_false]
  rw [hsb.1, hsb.2, List.length_dropLast, hlen]
  rw [ifPos (by decide), hG, cellsOf_groups length fits]

theorem not_ult_seven {x : Int} (h0 : 0 ≤ x) (h7 : x ≤ 7) :
    BV.relation 32 .ult 7 x = false := by
  rw [rel_ult, Int.emod_eq_of_lt h0 (by omega)]
  simp only [decide_eq_false_iff_not]
  omega

theorem parse_doubleColon {st st' : Ip6Model.AtonSt} {rest : List Int}
    (index : 0 ≤ (Ip6Model.afterColon st).cbi ∧ (Ip6Model.afterColon st).cbi ≤ 7)
    (single : rest.headD 0 ≠ 58)
    (zeros : Ip6Model.zeroRun (BV.norm 32 (Ip6Model.afterColon st).zeroBlocks).toNat
      { Ip6Model.afterColon st with cbv := 0 } = .ok st') :
    Ip6Model.parse 0 st (58 :: 58 :: rest) = Ip6Model.parse 0 st' rest := by
  have hult := not_ult_seven index.1 index.2
  have hs : (rest.headD 0 = 58) = False := propext ⟨single, False.elim⟩
  rw [Ip6Model.parse]
  simp only [ite_true, ne_eq, not_true_eq_false, false_and, ite_false, hult, Bool.false_eq_true,
    hs, zeros]

theorem getD_past (bs : List Int) (j : Nat) (h : bs.length ≤ j) : bs.getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem getD_snoc_zero (bs : List Int) (j : Nat) :
    (bs ++ [0]).getD j 0 = bs.getD j 0 := by
  by_cases h : j < bs.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [getD_past bs j (by omega)]
    by_cases e : j = bs.length
    · subst e; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]; simp
    · exact getD_past _ _ (by simp; omega)

theorem cellsOf_snoc_odd (c bs : List Int) (odd : bs.length % 2 = 1) :
    Ip6Meaning.cellsOf c (bs ++ [0]) = Ip6Meaning.cellsOf c bs := by
  unfold Ip6Meaning.cellsOf
  apply List.map_congr_left
  intro k _
  simp only [getD_snoc_zero, List.length_append, List.length_singleton]
  by_cases h1 : 2 * k + 1 < bs.length
  · rw [ifPos h1, ifPos (by omega)]
  · rw [ifNeg h1]
    by_cases h2 : 2 * k + 1 = bs.length
    · rw [ifPos (by omega), ifPos (by omega), getD_past bs (2 * k + 1) (by omega), Int.add_zero]
    · rw [ifNeg (by omega)]
      by_cases h3 : 2 * k < bs.length
      · rw [ifPos h3, ifPos (by omega)]
      · rw [ifNeg h3, ifNeg (by omega)]

theorem cellsOf_snoc_even (c bs : List Int) (even : bs.length % 2 = 0) :
    Ip6Meaning.cellsOf c (bs ++ [0]) = (Ip6Meaning.cellsOf c bs).set (bs.length / 2) 0 := by
  unfold Ip6Meaning.cellsOf
  apply List.ext_getElem
  · simp
  · intro k h1 _
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_set, List.getElem_map, List.getElem_range, getD_snoc_zero,
      List.length_append, List.length_singleton]
    by_cases hk : bs.length / 2 = k
    · rw [ifPos hk, ifNeg (by omega), ifPos (by omega), getD_past bs (2 * k) (by omega),
        Int.zero_mul]
    · rw [ifNeg hk]
      by_cases h2 : 2 * k + 1 < bs.length
      · rw [ifPos h2, ifPos (by omega)]
      · rw [ifNeg h2, ifNeg (by omega)]
        by_cases h3 : 2 * k < bs.length
        · rw [ifPos h3, ifPos (by omega)]
        · rw [ifNeg h3, ifNeg (by omega)]

theorem zr_step (c bs : List Int) (n : Nat)
    (fits : bs.length + (n + 1) ≤ 7) :
    Ip6Model.zeroRun (n + 1) (Ip6Meaning.blocksSt c ((n : Int) + 1) bs) =
      Ip6Model.zeroRun n (Ip6Meaning.blocksSt c n (bs ++ [0])) := by
  have hand : BV.binaryTotal 32 .and (bs.length : Int) 1 = ((bs.length % 2 : Nat) : Int) := by
    rw [and_low32]; push_cast; rfl
  rw [Ip6Model.zeroRun]
  simp only [Ip6Meaning.blocksSt, hand, bt_add, bt_sub, rel_ult]
  have h1 : ((bs.length : Int) + 1) % 2 ^ 32 = ((bs.length + 1 : Nat) : Int) := by
    push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : ((n : Int) + 1 - 1) % 2 ^ 32 = (n : Int) := by
    rw [Int.add_sub_cancel]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hlen : ((bs ++ [0]).length : Nat) = bs.length + 1 := by simp
  have h3 : decide ((7 : Int) % 2 ^ 32 < ((bs.length + 1 : Nat) : Int) % 2 ^ 32) = false := by
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    simp; omega
  have hidx : ((bs.length / 2 : Nat) : Int).toNat = bs.length / 2 := Int.toNat_natCast _
  rcases Nat.mod_two_eq_zero_or_one bs.length with e | e
  · simp only [e, ifNeg (show ¬ (((0 : Nat) : Int) ≠ 0) by decide), h1, h3, h2, hlen, hidx]
    rw [cellsOf_snoc_even c bs e, show (bs.length + 1) / 2 = bs.length / 2 by omega]
    rfl
  · have h4 : ((bs.length / 2 : Nat) + 1 : Int) % 2 ^ 32 = (((bs.length + 1) / 2 : Nat) : Int) := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    simp only [e, ifPos (show (((1 : Nat) : Int) ≠ 0) by decide), h1, h3, h2, hlen, h4]
    rw [cellsOf_snoc_odd c bs e]
    rfl

theorem zr_run (c : List Int) :
    ∀ (n : Nat) (bs : List Int), bs.length + n ≤ 7 →
      Ip6Model.zeroRun n (Ip6Meaning.blocksSt c n bs) =
        .ok (Ip6Meaning.blocksSt c 0 (bs ++ List.replicate n 0))
  | 0, bs, _ => by simp [Ip6Model.zeroRun]
  | n + 1, bs, fits => by
    have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by push_cast; rfl
    rw [hc, zr_step c bs n fits, zr_run c n (bs ++ [0]) (by simp; omega)]
    simp [List.replicate_succ]

theorem zeroRun_blocks {cells0 blocks : List Int} {zb : Int}
    (_range : ∀ b ∈ blocks, 0 ≤ b ∧ b < 65536) (_cells : cells0.length = 4)
    (fits : 0 ≤ zb ∧ blocks.length + zb.toNat ≤ 7) :
    Ip6Model.zeroRun (BV.norm 32 zb).toNat (Ip6Meaning.blocksSt cells0 zb blocks) =
      .ok (Ip6Meaning.blocksSt cells0 0 (blocks ++ List.replicate zb.toNat 0)) := by
  have hz : zb = (zb.toNat : Int) := (Int.toNat_of_nonneg fits.1).symm
  have hn : (BV.norm 32 zb).toNat = zb.toNat := by
    rw [norm_eq, Int.emod_eq_of_lt fits.1 (by omega)]
  rw [hn]
  conv => lhs; rw [hz]
  exact zr_run cells0 zb.toNat blocks fits.2

theorem hexDigits_head {v : Int} (range : 0 ≤ v ∧ v < 65536) :
    ∃ x xs, Ip6Model.hexDigits v = x :: xs ∧ x ≠ 58 := by
  unfold Ip6Model.hexDigits Ip6Model.xchar
  obtain ⟨h0, h1⟩ := range
  by_cases a : v < 4096 <;> by_cases b : v < 256 <;> by_cases c : v < 16 <;>
    simp only [a, b, c, ite_true, ite_false, List.nil_append,
      List.cons_append] <;>
    refine ⟨_, _, rfl, ?_⟩ <;> split <;> omega

theorem joinGroups_head {groups : List Int} (range : ∀ g ∈ groups, 0 ≤ g ∧ g < 65536) :
    (Ip6Meaning.joinGroups groups).headD 0 ≠ 58 := by
  unfold Ip6Meaning.joinGroups
  match groups with
  | [] => simp
  | g :: rest =>
    obtain ⟨x, xs, hx, hne⟩ := hexDigits_head (range g (by simp))
    cases rest with
    | nil => simp [hx, hne]
    | cons h t => simp [List.intercalate_cons_cons, hx, hne]

theorem split_groups {g : Nat → Int} {a b : Nat} (hab : a ≤ b) (hb : b ≤ 8)
    (zero : ∀ i, a ≤ i → i < b → g i = 0) :
    (List.range a).map g ++ List.replicate (b - a) 0 ++ ((List.range 8).drop b).map g =
      (List.range 8).map g := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_append, List.getElem_map, List.getElem_range, List.getElem_drop,
      List.getElem_replicate, List.length_append, List.length_map, List.length_range,
      List.length_replicate]
    split
    · split
      · rfl
      · rw [zero i (by omega) (by omega)]
    · congr 1; omega

theorem aton_done {text cells0 words : List Int} {zb : Int} {st : Ip6Model.AtonSt}
    (hc : Ip6Model.countColons 8 text = some (zb, 0))
    (hp : Ip6Model.parse 0 ⟨0, 0, 0, zb, cells0⟩ text = .done st false)
    (hcells : (Ip6Model.storeBlock st).cells.map htonl = words)
    (hcbi : (Ip6Model.storeBlock st).cbi = 7) :
    Ip6Model.ip6Aton text cells0 = (1, words) := by
  unfold Ip6Model.ip6Aton
  rw [hc]
  simp only
  rw [hp]
  simp [hcells, hcbi]

theorem parse_dc {cells0 P rest : List Int} {zb : Int} {st : Ip6Model.AtonSt}
    (hst : { Ip6Model.afterColon st with cbv := 0 } = Ip6Meaning.blocksSt cells0 zb P)
    (range : ∀ x ∈ P, 0 ≤ x ∧ x < 65536) (cells : cells0.length = 4)
    (fits : 0 ≤ zb ∧ P.length + zb.toNat ≤ 7) (single : rest.headD 0 ≠ 58) :
    Ip6Model.parse 0 st (58 :: 58 :: rest) =
      Ip6Model.parse 0 (Ip6Meaning.blocksSt cells0 0 (P ++ List.replicate zb.toNat 0)) rest := by
  have hcbi : (Ip6Model.afterColon st).cbi = P.length := by
    have := congrArg Ip6Model.AtonSt.cbi hst
    simpa [Ip6Meaning.blocksSt] using this
  have hzb : (Ip6Model.afterColon st).zeroBlocks = zb := by
    have := congrArg Ip6Model.AtonSt.zeroBlocks hst
    simpa [Ip6Meaning.blocksSt] using this
  apply parse_doubleColon (by omega) single
  rw [hzb, hst]
  exact zeroRun_blocks range cells fits

theorem parse_tail {cells0 Q R words : List Int} (cells : cells0.length = 4)
    (range : ∀ x ∈ Q ++ R, 0 ≤ x ∧ x < 65536) (len : Q.length + R.length = 8)
    (groups : Q ++ R = Ip6Meaning.groupsOf words) (hw : words.length = 4)
    (fits : ∀ w ∈ words, FitsU32 w) (nonempty : R ≠ []) :
    ∃ st, Ip6Model.parse 0 (Ip6Meaning.blocksSt cells0 0 Q) (Ip6Meaning.joinGroups R) =
        .done st false ∧
      (Ip6Model.storeBlock st).cells.map htonl = words ∧ (Ip6Model.storeBlock st).cbi = 7 := by
  have hp := parse_groups (zb := 0) (rest := []) range cells nonempty (by omega)
  rw [List.append_nil] at hp
  refine ⟨_, hp.trans (by rw [Ip6Model.parse]), ?_⟩
  have hr : ∀ x ∈ (Q ++ R.dropLast) ++ [R.getLast nonempty], 0 ≤ x ∧ x < 65536 := by
    rwa [List.append_assoc, List.dropLast_concat_getLast nonempty]
  have hlen : (Q ++ R.dropLast).length < 8 := by
    simp only [List.length_append, List.length_dropLast]
    have : 0 < R.length := List.length_pos_iff.mpr nonempty
    omega
  obtain ⟨hc, hi⟩ := storeBlock_blocks (zb := 0) hr hlen cells
  refine ⟨?_, ?_⟩
  · rw [hc, List.append_assoc, List.dropLast_concat_getLast nonempty, groups]
    exact cellsOf_groups hw fits
  · rw [hi]
    have : 0 < R.length := List.length_pos_iff.mpr nonempty
    simp only [List.length_append, List.length_dropLast]
    omega

theorem roundTrip_run {words cells0 : List Int} {a : Nat} (length : words.length = 4)
    (fits : ∀ w ∈ words, FitsU32 w) (cells : cells0.length = 4)
    (run : Ip6Meaning.firstRun (ip6Group words) = some a) :
    Ip6Model.ip6Aton (Ip6Meaning.ip6Shape words) cells0 = (1, words) := by
  obtain ⟨ha7, -, -, -, hab, hb8, hzero, -⟩ := firstRun_some run
  have range : ∀ j, 0 ≤ ip6Group words j ∧ ip6Group words j < 65536 := group_range words
  have hshape : Ip6Meaning.ip6Shape words =
      Ip6Meaning.joinGroups ((List.range a).map (ip6Group words)) ++ 58 :: 58 ::
        Ip6Meaning.joinGroups (((List.range 8).drop (Ip6Meaning.runEnd (ip6Group words) a)).map
          (ip6Group words)) := by
    simp only [Ip6Meaning.ip6Shape, run, List.append_assoc, List.cons_append, List.nil_append]
  have hgroups := split_groups (by omega) hb8 hzero
  generalize Ip6Meaning.runEnd (ip6Group words) a = b at hab hb8 hzero hshape hgroups
  generalize hL : (List.range a).map (ip6Group words) = L at hshape hgroups
  generalize hR : ((List.range 8).drop b).map (ip6Group words) = R at hshape hgroups
  have hLlen : L.length = a := by rw [← hL]; simp
  have hRlen : R.length = 8 - b := by rw [← hR]; simp
  have rL : ∀ x ∈ L, 0 ≤ x ∧ x < 65536 := by
    rw [← hL]; intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact range j
  have rR : ∀ x ∈ R, 0 ≤ x ∧ x < 65536 := by
    rw [← hR]; intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx; exact range j
  obtain ⟨cL, nL⟩ := joinGroups_chars rL
  obtain ⟨cR, nR⟩ := joinGroups_chars rR
  have hn : (Ip6Meaning.ip6Shape words).count 58 = a - 1 + 2 + (8 - b - 1) := by
    rw [hshape, List.count_append, List.count_cons_self, List.count_cons_self, nL, nR, hLlen,
      hRlen]
    omega
  have hcount : Ip6Model.countColons 8 (Ip6Meaning.ip6Shape words) =
      some (8 - ((a - 1 + 2 + (8 - b - 1) : Nat) : Int), 0) := by
    rw [countColons_hex, hn]
    · rw [hshape]
      intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with hc | hc | hc | hc
      · exact cL c hc
      · exact Or.inl hc
      · exact Or.inl hc
      · exact cR c hc
    · rw [hn]; omega
  have hsingle : (Ip6Meaning.joinGroups R).headD 0 ≠ 58 := joinGroups_head rR
  have hinit : ∀ zb : Int, (⟨0, 0, 0, zb, cells0⟩ : Ip6Model.AtonSt) =
      Ip6Meaning.blocksSt cells0 zb [] := by
    intro zb
    simp [Ip6Meaning.blocksSt, cellsOf_nil cells]
  -- the groups before `::`, then `::` (block 0 when the run starts the address)
  obtain ⟨P, hP, hPlen, hPgroups⟩ : ∃ P : List Int,
      (∀ zb : Int, 0 ≤ zb → P.length + zb.toNat ≤ 7 →
        Ip6Model.parse 0 ⟨0, 0, 0, zb, cells0⟩ (Ip6Meaning.ip6Shape words) =
          Ip6Model.parse 0 (Ip6Meaning.blocksSt cells0 0 (P ++ List.replicate zb.toNat 0))
            (Ip6Meaning.joinGroups R)) ∧
      P.length = max a 1 ∧
      P ++ List.replicate (b - P.length) 0 = L ++ List.replicate (b - a) 0 := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero hLlen
      subst hL0
      refine ⟨[0], ?_, by simp, ?_⟩
      · intro zb hz hfit
        rw [hshape]
        have hst := afterColon_blocks (cells0 := cells0) (blocks := []) (zb := zb) (v := 0)
          (by simp) (by simp) cells
        rw [← hinit] at hst
        exact parse_dc hst (by simp) cells ⟨hz, hfit⟩ hsingle
      · simp only [List.length_singleton, List.nil_append, Nat.sub_zero, List.singleton_append]
        rw [← List.replicate_succ]
        congr 1
        omega
    · have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨L, ?_, by simp [hLlen]; omega, by rw [hLlen]⟩
      intro zb hz hfit
      rw [hshape, hinit]
      have hg := parse_groups (cells0 := cells0) (blocks := []) (groups := L) (zb := zb)
        (rest := 58 :: 58 :: Ip6Meaning.joinGroups R) (by simpa using rL) cells hne
        (by simp [hLlen]; omega)
      rw [hg]
      have hst := afterColon_blocks (cells0 := cells0) (blocks := L.dropLast) (zb := zb)
        (v := L.getLast hne) (by rwa [List.dropLast_concat_getLast hne])
        (by simp [hLlen]; omega) cells
      rw [List.dropLast_concat_getLast hne] at hst
      simp only [List.nil_append]
      exact parse_dc hst rL cells ⟨hz, hfit⟩ hsingle
  rcases Nat.lt_or_ge b 8 with hlt | hge
  · -- a nonzero group after the run
    have hR0 : R ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hzb : (8 - ((a - 1 + 2 + (8 - b - 1) : Nat) : Int)).toNat = b - P.length := by omega
    have hparse := hP (8 - ((a - 1 + 2 + (8 - b - 1) : Nat) : Int)) (by omega) (by omega)
    rw [hzb, hPgroups] at hparse
    have hr : ∀ x ∈ L ++ List.replicate (b - a) 0 ++ R, 0 ≤ x ∧ x < 65536 := by
      intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with (hx | ⟨-, rfl⟩) | hx
      · exact rL x hx
      · omega
      · exact rR x hx
    obtain ⟨st, hst, hc, hi⟩ := parse_tail (Q := L ++ List.replicate (b - a) 0) (R := R)
      (words := words) cells hr (by simp [hLlen, hRlen]; omega) hgroups length fits hR0
    exact aton_done hcount (hparse.trans hst) hc hi
  · -- the run reaches the end
    have hb : b = 8 := by omega
    subst hb
    have hR0 : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hR0
    have hzb : (8 - ((a - 1 + 2 + (8 - 8 - 1) : Nat) : Int)).toNat = 7 - P.length := by omega
    have hparse := hP (8 - ((a - 1 + 2 + (8 - 8 - 1) : Nat) : Int)) (by omega) (by omega)
    rw [hzb] at hparse
    have hQ : ∀ x ∈ P ++ List.replicate (7 - P.length) 0 ++ [0], 0 ≤ x ∧ x < 65536 := by
      have hr : ∀ x ∈ L ++ List.replicate (8 - a) 0, 0 ≤ x ∧ x < 65536 := by
        intro x hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with hx | ⟨-, rfl⟩
        · exact rL x hx
        · omega
      rwa [List.append_assoc, ← List.replicate_succ',
        show 7 - P.length + 1 = 8 - P.length by omega, hPgroups]
    obtain ⟨hc, hi⟩ := storeBlock_blocks (zb := 0) hQ (by simp [hPlen]; omega) cells
    have e : { Ip6Meaning.blocksSt cells0 0 (P ++ List.replicate (7 - P.length) 0) with cbv := 0 } =
        Ip6Meaning.blocksSt cells0 0 (P ++ List.replicate (7 - P.length) 0) := rfl
    rw [e] at hc hi
    refine aton_done hcount (hparse.trans (by rw [Ip6Meaning.joinGroups]; rfl)) ?_ ?_
    · rw [hc, List.append_assoc, ← List.replicate_succ',
        show 7 - P.length + 1 = 8 - P.length by omega, hPgroups]
      rw [List.append_nil] at hgroups
      rw [hgroups]
      exact cellsOf_groups length fits
    · rw [hi]; simp [hPlen]; omega

/-- A decimal digit is a hexadecimal digit, neither a colon nor a dot. -/
theorem digit_xdigit {c : Int} (lo : 48 ≤ c) (hi : c ≤ 57) :
    isXDigitB c = true ∧ c ≠ 58 ∧ c ≠ 46 := by
  have hn : BV.norm 8 c = c := by
    rw [norm_eq, show (2 : Int) ^ 8 = 256 by decide]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  refine ⟨?_, by omega, by omega⟩
  simp only [isXDigitB, isDigitB, inRangeB, hn, decide_eq_true_eq, Bool.or_eq_true,
    Bool.and_eq_true]
  exact Or.inl (Or.inl ⟨lo, hi⟩)

/-- The digits of a byte. -/
theorem decimal_digits {b : Int} (lo : 0 ≤ b) (hi : b < 256) :
    ∀ c ∈ Ip4Model.decimal b, 48 ≤ c ∧ c ≤ 57 := by
  unfold Ip4Model.decimal
  split
  · intro c hc; simp at hc; omega
  · split
    · intro c hc; simp at hc; omega
    · intro c hc; simp at hc; omega

/-- The colon count skips the digits before a dot. -/
theorem countColons_digits (zb : Int) (rest : List Int) :
    ∀ ds : List Int, (∀ c ∈ ds, 48 ≤ c ∧ c ≤ 57) →
      Ip6Model.countColons zb (ds ++ rest) = Ip6Model.countColons zb rest := by
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons c ds ih =>
    intro h
    obtain ⟨hx, h58, h46⟩ := digit_xdigit (h c List.mem_cons_self).1 (h c List.mem_cons_self).2
    rw [List.cons_append, Ip6Model.countColons, ifNeg h58, ifNeg h46, ifPos hx]
    exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- A printed IPv4 address: the first byte's digits, a dot, the rest. -/
theorem ip4Text_first (word : Int) :
    ∃ rest, Ip4Model.ip4Text word = Ip4Model.decimal (word % 256) ++ 46 :: rest := by
  unfold Ip4Model.ip4Text Ip4Model.dotted
  simp only [wordBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp only [List.append_assoc, List.singleton_append]
  exact ⟨_, rfl⟩

/-- The count: three colons, `FFFF`, the first byte's digits, the dot with
`zero_blocks = 5`. -/
theorem countColons_mapped (word : Int) :
    Ip6Model.countColons 8 (Ip6Model.mappedPrefix ++ Ip4Model.ip4Text word) = some (4, 1) := by
  obtain ⟨rest, hr⟩ := ip4Text_first word
  have hpre : Ip6Model.mappedPrefix = [58, 58, 70, 70, 70, 70, 58] := by decide
  have s8 : BV.binaryTotal 32 .sub 8 1 = 7 := by decide
  have s7 : BV.binaryTotal 32 .sub 7 1 = 6 := by decide
  have s6 : BV.binaryTotal 32 .sub 6 1 = 5 := by decide
  have s5 : BV.binaryTotal 32 .sub 5 1 = 4 := by decide
  have h70 : ((70 : Int) = 58) = False := by decide
  have h70' : ((70 : Int) = 46) = False := by decide
  have hx : isXDigitB 70 = true := by decide
  rw [hpre, hr]
  simp only [List.cons_append, List.nil_append, Ip6Model.countColons, ite_true, s8, s7, s6,
    h70, h70', hx, ite_false]
  rw [countColons_digits _ _ _ (decimal_digits (by omega) (by omega)), Ip6Model.countColons]
  have h46 : ((46 : Int) = 58) = False := by decide
  simp only [s5, h46, ite_false, ite_true, true_or]

/-- The first colon of `::`: block 0 stored as zero, the block index 1. -/
theorem afterColon_first (a b c d : Int) :
    Ip6Model.afterColon ⟨0, 0, 0, 4, [a, b, c, d]⟩ = ⟨0, 1, 0, 4, [0, b, c, d]⟩ := by
  have h1 : BV.binaryTotal 32 .and 0 1 = 0 := by decide
  have h2 : BV.binaryTotal 32 .shl 0 16 = 0 := by decide
  have h3 : BV.binaryTotal 32 .add 0 1 = 1 := by decide
  simp only [Ip6Model.afterColon, Ip6Model.storeBlock, h1, h2, ne_eq, not_true_eq_false,
    ite_false, h3]
  rfl

/-- The four zero blocks of `::` (blocks 1 to 4): cells 1 and 2 cleared. -/
theorem zeroRun_four (b c d : Int) :
    Ip6Model.zeroRun 4 ⟨0, 1, 0, 4, [0, b, c, d]⟩ = .ok ⟨2, 5, 0, 0, [0, 0, 0, d]⟩ := by
  have a1 : BV.binaryTotal 32 .and 1 1 = 1 := by decide
  have a2 : BV.binaryTotal 32 .and 2 1 = 0 := by decide
  have a3 : BV.binaryTotal 32 .and 3 1 = 1 := by decide
  have a4 : BV.binaryTotal 32 .and 4 1 = 0 := by decide
  have d0 : BV.binaryTotal 32 .add 0 1 = 1 := by decide
  have d1 : BV.binaryTotal 32 .add 1 1 = 2 := by decide
  have d2 : BV.binaryTotal 32 .add 2 1 = 3 := by decide
  have d3 : BV.binaryTotal 32 .add 3 1 = 4 := by decide
  have d4 : BV.binaryTotal 32 .add 4 1 = 5 := by decide
  have s4 : BV.binaryTotal 32 .sub 4 1 = 3 := by decide
  have s3 : BV.binaryTotal 32 .sub 3 1 = 2 := by decide
  have s2 : BV.binaryTotal 32 .sub 2 1 = 1 := by decide
  have s1 : BV.binaryTotal 32 .sub 1 1 = 0 := by decide
  have n1 : ((1 : Int) = 0) = False := by decide
  have t0 : (0 : Int).toNat = 0 := by decide
  have t1 : (1 : Int).toNat = 1 := by decide
  have t2 : (2 : Int).toNat = 2 := by decide
  have u2 : BV.relation 32 .ult 7 2 = false := by decide
  have u3 : BV.relation 32 .ult 7 3 = false := by decide
  have u4 : BV.relation 32 .ult 7 4 = false := by decide
  have u5 : BV.relation 32 .ult 7 5 = false := by decide
  simp only [Ip6Model.zeroRun, a1, a2, a3, a4, d0, d1, d2, d3, d4, s1, s2, s3, s4, u2, u3, u4, u5,
    ne_eq, not_true_eq_false, n1, not_false_eq_true, ite_true, ite_false,
    Bool.false_eq_true, t0, t1, t2]
  rfl

/-- An `F` is the digit 15. -/
theorem addDigit_F (st : Ip6Model.AtonSt) :
    Ip6Model.addDigit st 70 =
      { st with cbv := BV.binaryTotal 32 .add (BV.binaryTotal 32 .shl st.cbv 4) 15 } := by
  have h1 : isDigitB 70 = false := by decide
  have h2 : isLowerB 70 = false := by decide
  have h3 : BV.norm 32 (10 + (70 - 65)) = 15 := by decide
  simp only [Ip6Model.addDigit, h1, h2, h3, Bool.false_eq_true, ite_false]

/-- An `F` in the parse loop. -/
theorem parse_F (check : Int) (st : Ip6Model.AtonSt) (rest : List Int) :
    Ip6Model.parse check st (70 :: rest) = Ip6Model.parse check (Ip6Model.addDigit st 70) rest := by
  have h1 : ((70 : Int) = 58) = False := by decide
  have h2 : isXDigitB 70 = true := by decide
  rw [Ip6Model.parse]
  simp only [h1, h2, ite_false, ite_true]

/-- `FFFF`, block 5. -/
theorem parse_FFFF (d : Int) (rest : List Int) :
    Ip6Model.parse 1 ⟨2, 5, 0, 0, [0, 0, 0, d]⟩ (70 :: 70 :: 70 :: 70 :: rest) =
      Ip6Model.parse 1 ⟨2, 5, 65535, 0, [0, 0, 0, d]⟩ rest := by
  have e1 : BV.binaryTotal 32 .add (BV.binaryTotal 32 .shl 0 4) 15 = 15 := by decide
  have e2 : BV.binaryTotal 32 .add (BV.binaryTotal 32 .shl 15 4) 15 = 255 := by decide
  have e3 : BV.binaryTotal 32 .add (BV.binaryTotal 32 .shl 255 4) 15 = 4095 := by decide
  have e4 : BV.binaryTotal 32 .add (BV.binaryTotal 32 .shl 4095 4) 15 = 65535 := by decide
  simp only [parse_F, addDigit_F, e1, e2, e3, e4]

/-- The colon after `FFFF`: block 5 stored into cell 2, the block index 6. -/
theorem afterColon_FFFF (d : Int) :
    Ip6Model.afterColon ⟨2, 5, 65535, 0, [0, 0, 0, d]⟩ = ⟨3, 6, 65535, 0, [0, 0, 65535, d]⟩ := by
  have h1 : BV.binaryTotal 32 .and 5 1 = 1 := by decide
  have h2 : BV.binaryTotal 32 .or 0 65535 = 65535 := by decide
  have h3 : BV.binaryTotal 32 .add 2 1 = 3 := by decide
  have h4 : BV.binaryTotal 32 .add 5 1 = 6 := by decide
  have n1 : ((1 : Int) = 0) = False := by decide
  have t2 : (2 : Int).toNat = 2 := by decide
  simp only [Ip6Model.afterColon, Ip6Model.storeBlock, h1, n1, ne_eq, not_false_eq_true,
    ite_true, t2, h3, h4]
  simp only [List.getD_cons_succ, List.getD_cons_zero, h2]
  rfl

/-- `::FFFF:` and the dotted text: `ip4addr_aton` reads the text, the `goto`. -/
theorem parse_mapped (a b c d val : Int) (t : List Int)
    (ip4 : Ip4Model.ip4Aton t = some val) :
    Ip6Model.parse 1 ⟨0, 0, 0, 4, [a, b, c, d]⟩ (58 :: 58 :: 70 :: 70 :: 70 :: 70 :: 58 :: t) =
      .done ⟨3, 7, 65535, 0, [0, 0, 65535, htonl (htonl val)]⟩ true := by
  have n16 : ((1 : Int) = 6) = False := by decide
  have u1 : BV.relation 32 .ult 7 1 = false := by decide
  have h70 : ((70 : Int) = 58) = False := by decide
  have n4 : (BV.norm 32 4).toNat = 4 := by decide
  have d6 : BV.binaryTotal 32 .add 6 1 = 7 := by decide
  rw [Ip6Model.parse, ifPos rfl, afterColon_first]
  simp only [n16, and_false, ite_false, u1, Bool.false_eq_true, List.headD_cons, h70, n4,
    zeroRun_four, ite_true]
  rw [parse_FFFF, Ip6Model.parse, ifPos rfl, afterColon_FFFF]
  simp only [ip4, d6]
  rfl

theorem roundTrip_mapped {words cells0 : List Int} (length : words.length = 4)
    (fits : ∀ w ∈ words, FitsU32 w) (cells : cells0.length = 4)
    (mapped : Ip6Model.isMapped words) :
    Ip6Model.ip6Aton (Ip6Model.mappedPrefix ++ Ip4Model.ip4Text (words.getD 3 0)) cells0 =
      (1, words) := by
  match words, length, cells0, cells with
  | [w0, w1, w2, w3], _, [a, b, c, d], _ =>
    obtain ⟨m0, m1, m2⟩ := mapped
    simp only [List.getD_cons_zero, List.getD_cons_succ] at m0 m1 m2 ⊢
    subst m0 m1 m2
    obtain ⟨val, hval, hw⟩ := ip4_roundTrip (fits w3 (by simp))
    have hpre : Ip6Model.mappedPrefix ++ Ip4Model.ip4Text w3 =
        58 :: 58 :: 70 :: 70 :: 70 :: 70 :: 58 :: Ip4Model.ip4Text w3 := by
      rw [show Ip6Model.mappedPrefix = [58, 58, 70, 70, 70, 70, 58] by decide]
      rfl
    rw [Ip6Model.ip6Aton, countColons_mapped, hpre]
    dsimp only
    rw [parse_mapped a b c d val _ hval]
    have z : htonl 0 = 0 := by decide
    have f : htonl 65535 = IP4_MAPPED_WORD2 := by decide
    have hw3 : htonl (htonl (htonl val)) = w3 := by rw [htonl_htonl (htonl_fits val), hw]
    simp only [ite_true, List.map_cons, List.map_nil, z, f, hw3]

/-- The loop adds at most five characters per block, none of them NUL. -/
theorem blocksFrom_text_aux (words : List Int) :
    ∀ (k j : Nat) (st : Ip6Model.NtoaSt), st.out.length ≤ 5 * j → (0 : Int) ∉ st.out →
      (Ip6Model.blocksFrom (ip6Group words) k j st).length ≤ 5 * (j + k) ∧
        (0 : Int) ∉ Ip6Model.blocksFrom (ip6Group words) k j st := by
  intro k
  induction k with
  | zero => intro j st hl hz; exact ⟨by simpa [Ip6Model.blocksFrom] using hl, by simpa [Ip6Model.blocksFrom] using hz⟩
  | succ k ih =>
    intro j st hl hz
    have hd := hexDigits_chars (group_range words j)
    have hpl : ∀ f : Int,
        (({ out := st.out ++ (if 0 < j then [58] else []) ++ Ip6Model.hexDigits (ip6Group words j),
            flag := f } : Ip6Model.NtoaSt).out.length ≤ 5 * (j + 1)) ∧
        (0 : Int) ∉ ({ out := st.out ++ (if 0 < j then [58] else []) ++
            Ip6Model.hexDigits (ip6Group words j), flag := f } : Ip6Model.NtoaSt).out := by
      intro f
      refine ⟨?_, ?_⟩
      · simp only [List.length_append]
        split <;> simp <;> omega
      · simp only [List.mem_append, not_or]
        refine ⟨⟨hz, ?_⟩, fun h => (hd.2.2 0 h).1 rfl⟩
        split <;> simp
    have hcol : (st.out ++ [58]).length ≤ 5 * (j + 1) ∧ (0 : Int) ∉ st.out ++ [58] := by
      refine ⟨by simp; omega, ?_⟩
      simp [hz]
    have step : ∀ next : Ip6Model.NtoaSt, next.out.length ≤ 5 * (j + 1) → (0 : Int) ∉ next.out →
        (Ip6Model.blocksFrom (ip6Group words) k (j + 1) next).length ≤ 5 * (j + (k + 1)) ∧
          (0 : Int) ∉ Ip6Model.blocksFrom (ip6Group words) k (j + 1) next := by
      intro next h1 h2
      have := ih (j + 1) next h1 h2
      exact ⟨by omega, this.2⟩
    simp only [Ip6Model.blocksFrom, Ip6Model.block]
    split <;> rename_i heq
    · split at heq
      · split at heq
        · cases heq
        · split at heq
          · split at heq
            · cases heq; exact step _ hcol.1 hcol.2
            · cases heq; exact step _ (hpl _).1 (hpl _).2
          · split at heq
            · cases heq; exact step _ (by omega) hz
            · cases heq; exact step _ (hpl _).1 (hpl _).2
      · cases heq; exact step _ (hpl _).1 (hpl _).2
    · split at heq
      · split at heq
        · cases heq; exact ⟨by simp; omega, by simp [hz]⟩
        · split at heq
          · split at heq <;> cases heq
          · split at heq <;> cases heq
      · cases heq

theorem ip6Text_text (words : List Int) :
    (Ip6Model.ip6Text words).length ≤ 40 ∧ (0 : Int) ∉ Ip6Model.ip6Text words := by
  unfold Ip6Model.ip6Text
  split
  · have h4 := ip4Text_text (words.getD 3 0)
    refine ⟨?_, ?_⟩
    · simp only [List.length_append]
      have : Ip6Model.mappedPrefix.length = 7 := by decide
      omega
    · simp only [List.mem_append, not_or]
      refine ⟨by decide, fun h => ?_⟩
      rcases h4.2 0 h with h | h <;> omega
  · exact blocksFrom_text_aux words 8 0 ⟨[], 0⟩ (by simp) (by simp)

theorem ip6_roundTrip {words cells0 : List Int} (length : words.length = 4)
    (fits : ∀ w ∈ words, FitsU32 w) (cells : cells0.length = 4)
    (notPast : ¬ NtoaReadsPastAddress words) :
    Ip6Model.ip6Aton (Ip6Model.ip6Text words) cells0 = (1, words) := by
  unfold Ip6Model.ip6Text
  split
  · exact roundTrip_mapped length fits cells ‹_›
  · rw [blocks_shape notPast]
    cases run : Ip6Meaning.firstRun (ip6Group words) with
    | none => exact roundTrip_full length fits cells run
    | some a => exact roundTrip_run length fits cells run

end RT6

theorem lwipMain6_ok :
    LHL.WP.ProgramWp (specContracts LHL.Bench.ClibMain.LwipMain6.program.table Lwip.Specs.contractTable) LHL.Bench.ClibMain.LwipMain6.spec LHL.Bench.ClibMain.LwipMain6.program := by
  refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  simp only [LwipMain6.spec, ip6RoundTrip, ProgramSpec.toSpec, RegionsPre, MemoryReadyAt, RegionBefore,
    RegionValid, PairwiseDisjoint, Disjoint, IP6_ADDR_CELLS, IP6ADDR_STRLEN_MAX, memory, region,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpre ⊢
  obtain ⟨⟨⟨hcap, hff, hab16, himg⟩, ⟨haff, ⟨ha0, -, hal⟩, hab⟩, ⟨hbff, ⟨hb0, -, hbl⟩, hbb⟩,
    ⟨hkff, ⟨hk0, -, hkl⟩, hkb⟩, ⟨⟨d1, d2⟩, d3, -, -⟩, hfits⟩, hnp⟩ := hpre
  simp only [StaticMemory.firstFree, StaticMemory.ip4MappedHeaderAddr, StaticMemory.ip4MappedHeader,
    arenaCells, Int.ofNat_eq_natCast, List.length_cons, List.length_nil] at *
  simp only [ip6ProgramMain]
  wp_call
  case pre => simp only [ArenaReset.spec]; omega
  case post =>
  rintro γ1 rfl
  simp only [Globals.setVar]
  wp_step
  wp_step
  wp_call
  case pre =>
    simp only [Ip6Ntoa.spec, BelowArena, ArenaRoom, IP6_ADDR_CELLS, IP6ADDR_STRLEN_MAX, memory, region,
      Int.ofNat_eq_natCast, Disjoint, StaticMemory.firstFree]
    wp_eval
    refine ⟨⟨by omega, by omega⟩, hnp, ?_⟩
    simp only [StaticMemory.ip4MappedHeaderAddr, StaticMemory.ip4MappedHeader, List.length_cons, List.length_nil]
    refine ⟨by omega, ⟨by omega, by omega⟩, by omega, himg, hcap, by omega, by omega⟩
  case post =>
  rintro v γ2 ⟨rfl, C2, rfl, hC2⟩
  simp only [withMemory, Globals.putArr, memory, region, State.updGVar] at hC2 ⊢
  wp_eval at hC2
  simp only [IP6_ADDR_CELLS, show (4 : Int).toNat = 4 from rfl] at hC2 hfits hnp ⊢
  generalize hM : σ₀.glob.arrs "mem" = M at *
  generalize hW : List.take 4 (List.drop (σ₀.glob.vars "rt_addr").toNat M) = words at *
  have hT := RT6.ip6Text_text words
  have hwl : words.length = 4 := by rw [← hW]; simp; omega
  have hC2len : C2.length = M.length := by rw [hC2.1, writeBlock_length (by simp; omega)]
  have htx : ∀ γ : GlobalState, γ.arrs "mem" = C2 → textAt γ (σ₀.glob.vars "rt_buf") = Ip6Model.ip6Text words :=
    fun γ h => textAt_written γ C2 M _ _ _ h hC2 (fun x hx e => hT.2 (e ▸ hx)) hb0 (by omega) (by omega)
  wp_step
  refine WpD.ite_true (by wp_eval) ?_
  wp_call
  case pre =>
    simp only [Ip6Aton.spec, BelowArena, ArenaRoom, IP6_ADDR_CELLS, TextBelowArena, memory, Disjoint,
      Int.ofNat_eq_natCast]
    rw [htx _ (by simp [State.updLocal, State.updArr, upd])]
    wp_eval [hM]
    omega
  case post =>
  rintro v γ4 ⟨hv, C4, rfl, hC4⟩
  rw [htx _ (by simp [State.updLocal, State.updArr, upd])] at hv hC4
  simp only [region, memory, State.updLocal, State.updArr, State.updGVar, IP6_ADDR_CELLS] at hv hC4
  wp_eval [hM] at hv hC4
  have hcells : (List.take 4 (List.drop (σ₀.glob.vars "rt_back").toNat C2)).length = 4 := by simp; omega
  rw [RT6.ip6_roundTrip hwl hfits hcells hnp] at hv hC4
  subst hv
  refine WpD.gassign rfl ?_
  have hC4len : C4.length = M.length := by rw [hC4.1, writeBlock_length (by simp; omega), hC2len]
  have hC4r : ∀ i : Nat, (i : Int) < σ₀.glob.vars "rt_arena_base" →
      C4[i]?.getD 0 = (writeBlock C2 (σ₀.glob.vars "rt_back") words)[i]?.getD 0 := by
    intro i hi
    have := hC4.2 i hi
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
  have hC2r : ∀ i : Nat, (i : Int) < σ₀.glob.vars "rt_arena_base" →
      C2[i]?.getD 0 = (writeBlock M (σ₀.glob.vars "rt_buf") (Ip6Model.ip6Text words ++ [0]))[i]?.getD 0 := by
    intro i hi
    have := hC2.2 i hi
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
  simp only [RoundTripPost, HoldsText, UnchangedBelow, region, memory, withMemory, Globals.putArr,
    State.updGVar, State.updLocal, State.updArr, Exit.state]
  wp_eval [hM]
  refine ⟨?_, ?_, ?_⟩
  · rw [hW]
    apply Lib.ext_getD
    · simp only [List.length_take, List.length_drop, hC4len, hwl]; omega
    · intro i hi
      simp only [List.length_take, List.length_drop, hC4len] at hi
      rw [Lib.getD_take, ifPos (by omega), Lib.getD_drop, hC4r _ (by omega),
        getD_writeBlock (by rw [hC2len]; omega), ifPos (by omega)]
      congr 2; omega
  · rw [Lib.mem_iff_getD]
    refine ⟨(Ip6Model.ip6Text words).length, by simp only [List.length_take, List.length_drop, hC4len]; omega, ?_⟩
    rw [Lib.getD_take, ifPos (by omega), Lib.getD_drop, hC4r _ (by omega),
      getD_writeBlock_out (by rw [hC2len]; omega) (by omega),
      hC2r _ (by omega), getD_writeBlock (by simp; omega), ifPos (by simp <;> omega), Lib.getD_append,
      ifNeg (by omega)]
    simp
  · intro i hi hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hnot
    rw [hC4r _ hi, getD_writeBlock_out (by rw [hC2len]; omega) (by omega),
      hC2r _ hi, getD_writeBlock_out (by simp; omega) (by simp; omega)]
