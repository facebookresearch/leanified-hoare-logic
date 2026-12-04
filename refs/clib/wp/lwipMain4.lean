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

theorem bt_mul (w : Nat) (a b : Int) : BV.binaryTotal w .mul a b = (a * b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_mul]

theorem bt_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_or]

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

theorem lwipMain4_ok :
    LHL.WP.ProgramWp (specContracts LHL.Bench.ClibMain.LwipMain4.program.table Lwip.Specs.contractTable) LHL.Bench.ClibMain.LwipMain4.spec LHL.Bench.ClibMain.LwipMain4.program := by
  refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  simp only [LwipMain4.spec, ip4RoundTrip, ProgramSpec.toSpec, RegionsPre, MemoryReadyAt, RegionBefore,
    RegionValid, PairwiseDisjoint, Disjoint, IP4_ADDR_CELLS, IP4ADDR_STRLEN_MAX, memory, region,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpre ⊢
  obtain ⟨⟨hcap, hff, hab16, himg⟩, ⟨haff, ⟨ha0, -, hal⟩, hab⟩, ⟨hbff, ⟨hb0, -, hbl⟩, hbb⟩,
    ⟨hkff, ⟨hk0, -, hkl⟩, hkb⟩, ⟨⟨d1, d2⟩, d3, -, -⟩, hfits⟩ := hpre
  simp only [StaticMemory.firstFree, StaticMemory.ip4MappedHeaderAddr, StaticMemory.ip4MappedHeader,
    arenaCells, Int.ofNat_eq_natCast, List.length_cons, List.length_nil] at *
  have hw : FitsU32 ((σ₀.glob.arrs "mem")[(σ₀.glob.vars "rt_addr").toNat]?.getD 0) := by
    apply hfits
    rw [Lib.mem_iff_getD]
    exact ⟨0, by simp; omega, by rw [Lib.getD_take, ifPos (by decide), Lib.getD_drop, Nat.add_zero]⟩
  simp only [ip4ProgramMain]
  wp_call
  case pre => simp only [ArenaReset.spec]; omega
  case post =>
  rintro γ1 rfl
  simp only [Globals.setVar]
  wp_step
  wp_step
  wp_call
  case pre =>
    simp only [Ip4Ntoa.spec, BelowArena, ArenaRoom, IP4_ADDR_CELLS, IP4ADDR_STRLEN_MAX, memory,
      Int.ofNat_eq_natCast]
    wp_eval
    omega
  case post =>
  rintro v γ2 ⟨rfl, C2, rfl, hC2⟩
  simp only [withMemory, Globals.putArr, memory, cell, State.updGVar] at hC2 ⊢
  wp_eval at hC2
  generalize hM : σ₀.glob.arrs "mem" = M at *
  generalize hw' : M[(σ₀.glob.vars "rt_addr").toNat]?.getD 0 = w at hw hC2
  have hT := ip4Text_text w
  have hC2len : C2.length = M.length := by rw [hC2.1, writeBlock_length (by simp; omega)]
  have htx : ∀ γ : GlobalState, γ.arrs "mem" = C2 → textAt γ (σ₀.glob.vars "rt_buf") = Ip4Model.ip4Text w :=
    fun γ h => textAt_written γ C2 M _ _ _ h hC2 (fun x hx => by have := hT.2 x hx; omega) hb0
      (by omega) (by omega)
  wp_step
  refine WpD.ite_true (by wp_eval) ?_
  wp_call
  case pre =>
    simp only [Ip4Aton.spec, BelowArena, ArenaRoom, IP4_ADDR_CELLS, TextBelowArena, memory,
      Int.ofNat_eq_natCast]
    rw [htx _ (by simp [State.updLocal, State.updArr, upd])]
    wp_eval [hM]
    omega
  case post =>
  rintro v γ4 ⟨C4, rfl, hm⟩
  rw [htx _ (by simp [State.updLocal, State.updArr, upd])] at hm
  obtain ⟨val, hval, htv⟩ := ip4_roundTrip hw
  rw [hval] at hm
  obtain ⟨rfl, hC4⟩ := hm
  simp only [memory, State.updLocal, State.updArr, State.updGVar] at hC4
  wp_eval [hM] at hC4
  refine WpD.gassign rfl ?_
  have hC4len : C4.length = M.length := by rw [hC4.1, List.length_set, hC2len]
  have hC4r : ∀ i : Nat, (i : Int) < σ₀.glob.vars "rt_arena_base" →
      C4[i]?.getD 0 = if (σ₀.glob.vars "rt_back").toNat = i then htonl val else C2[i]?.getD 0 := by
    intro i hi
    have := hC4.2 i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Lib.getD_set] at this
    rw [this]
    by_cases h : (σ₀.glob.vars "rt_back").toNat = i
    · rw [ifPos ⟨h, by omega⟩, ifPos h]
    · rw [ifNeg (by omega), ifNeg h]
  have hC2r : ∀ i : Nat, (i : Int) < σ₀.glob.vars "rt_arena_base" →
      C2[i]?.getD 0 = (writeBlock M (σ₀.glob.vars "rt_buf") (Ip4Model.ip4Text w ++ [0]))[i]?.getD 0 := by
    intro i hi
    have := hC2.2 i hi
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
  simp only [RoundTripPost, HoldsText, UnchangedBelow, region, memory, withMemory, Globals.putArr,
    State.updGVar, State.updLocal, State.updArr, Exit.state]
  wp_eval [hM]
  refine ⟨?_, ?_, ?_⟩
  · apply Lib.ext_getD
    · simp only [List.length_take, List.length_drop, hC4len]; omega
    · intro i hi
      simp only [List.length_take, List.length_drop, hC4len] at hi
      obtain rfl : i = 0 := by omega
      rw [Lib.getD_take, ifPos (by decide), Lib.getD_drop, Lib.getD_take, ifPos (by decide), Lib.getD_drop,
        Nat.add_zero, Nat.add_zero, hC4r _ (by omega), ifPos rfl, htv, hw']
  · rw [Lib.mem_iff_getD]
    refine ⟨(Ip4Model.ip4Text w).length, by simp only [List.length_take, List.length_drop, hC4len]; omega, ?_⟩
    rw [Lib.getD_take, ifPos (by omega), Lib.getD_drop, hC4r _ (by omega), ifNeg (by omega),
      hC2r _ (by omega), getD_writeBlock (by simp; omega), ifPos (by simp <;> omega), Lib.getD_append,
      ifNeg (by omega)]
    simp
  · intro i hi hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hnot
    rw [hC4r _ hi, ifNeg (by omega),
      hC2r _ hi, getD_writeBlock_out (by simp; omega) (by simp; omega)]
