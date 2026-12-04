/-! Reference proof for `sodiumMain` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format LHL.Bench.ClibMain

abbrev P : Program := SodiumMain.program
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem encodedLenMacro_eq
    {binLen variant : Int} (valid : ValidVariant variant) (fits : FitsSize binLen)
    (bound : binLen / 3 ≤ (SIZE_MAX - 5) / 4) :
    encodedLenMacro binLen variant = (b64Length variant binLen.toNat : Int) + 1 := by
  obtain ⟨lo, hi⟩ := fits
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le lo
  have hN : N < 2 ^ 64 := by omega
  have hq : N / 3 ≤ (2 ^ 64 - 6) / 4 := by
    simp only [SIZE_MAX] at bound; omega
  have hdiv : BitVec.ofNat 64 N / 3 = BitVec.ofNat 64 (N / 3) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt hN]
    omega
  have hdiv' : BitVec.ofNat 64 N / 3#64 = BitVec.ofNat 64 (N / 3) := hdiv
  have hrem : BitVec.ofNat 64 N - BitVec.ofNat 64 (N / 3) * 3 = BitVec.ofNat 64 (N % 3) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_mul]
    omega
  have hcond : ¬ (BitVec.allOnes 64 - 5) / 4 < BitVec.ofNat 64 (N / 3) := by
    rw [BitVec.lt_def]; simp; omega
  have hr : N % 3 < 3 := Nat.mod_lt _ (by decide)
  simp only [encodedLenMacro, BitVec.ofInt_natCast, BitVec.natCast_eq_ofNat, hdiv, hdiv',
    hrem, hcond, ite_false, Int.toNat_natCast]
  have key : ∀ k : BitVec 64, k.toNat ≤ 4 →
      ((BitVec.ofNat 64 (N / 3) * 4#64 + k + 1).toNat = 4 * (N / 3) + k.toNat + 1) := by
    intro k hk
    simp [BitVec.toNat_add, BitVec.toNat_mul]
    omega
  simp only [ValidVariant, VARIANT_ORIGINAL, VARIANT_ORIGINAL_NO_PADDING, VARIANT_URLSAFE,
    VARIANT_URLSAFE_NO_PADDING] at valid
  have hNq : N = 3 * (N / 3) + N % 3 := by omega
  rcases valid with rfl | rfl | rfl | rfl <;>
  · generalize N % 3 = r at hr hNq
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    · rw [key _ (by decide)]
      simp [b64Length, sextetCount, padLength, padded, VARIANT_ORIGINAL, VARIANT_URLSAFE]
      omega

theorem norm8 (x : Int) : BV.norm 8 x = x % 256 := Lib.val_ofVal

theorem getD_writeBlock_inside {contents cells : List Int} {base : Int} {offset : Nat}
    (fits : base.toNat + cells.length ≤ contents.length) (inside : offset < cells.length) :
    (writeBlock contents base cells).getD (base.toNat + offset) 0 = cells.getD offset 0 := by
  have htake : (contents.take base.toNat).length = base.toNat := by
    rw [List.length_take]; omega
  unfold writeBlock
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    htake, Nat.add_sub_cancel_left, List.getElem?_append_left inside,
    ← List.getD_eq_getElem?_getD]

theorem region_length {state : Globals} {base length : Int}
    (valid : RegionValid state base length) :
    (region state base length).length = length.toNat := by
  obtain ⟨_, _, hfit⟩ := valid
  simp only [region, List.length_take, List.length_drop]
  omega

theorem writeBlock_length {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem byteString_getD {bytes : List Int} (valid : ByteString bytes) (n : Nat) :
    0 ≤ bytes.getD n 0 ∧ bytes.getD n 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bytes[n]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    exact valid v (List.mem_of_getElem? h)

theorem hexEncode_length (bytes : List Int) : (hexEncode bytes).length = 2 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b t ih => simp [hexEncode, ih]; omega

theorem hexValue_hexChar {n : Int} (h0 : 0 ≤ n) (h1 : n < 16) :
    hexValue (hexChar n) = some n := by
  unfold hexChar hexValue
  by_cases h : n < 10
  · rw [if_pos h, if_pos (by omega)]; congr 1; omega
  · rw [if_neg h, if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem hexDecode_hexEncode {bytes : List Int} (valid : ByteString bytes) :
    hexDecode (hexEncode bytes) = some bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    have hb := valid b (List.mem_cons_self ..)
    have hr : ByteString rest := fun v hv => valid v (List.mem_cons_of_mem _ hv)
    simp only [hexEncode, hexDecode]
    rw [hexValue_hexChar (by omega) (by omega), hexValue_hexChar (by omega) (by omega), ih hr]
    simp only [Option.some.injEq, List.cons.injEq, and_true]
    omega

theorem byteAt_range {bytes : List Int} (valid : ByteString bytes) (n : Nat) :
    0 ≤ byteAt bytes n ∧ byteAt bytes n < 256 := byteString_getD valid n

theorem sextets_length (x : List Int) : (sextets x).length = sextetCount x.length := by
  simp [sextets]

theorem sextet_range (x : List Int) (c : Nat) : 0 ≤ sextet x c ∧ sextet x c < 64 := by
  unfold sextet
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

theorem sextetCount_facts (n : Nat) :
    3 * sextetCount n / 4 = n ∧ 6 * sextetCount n % 8 ≤ 4 ∧
      6 * sextetCount n % 8 / 2 = (4 - sextetCount n % 4) % 4 ∧
      sextetCount n = 4 * n / 3 + (if 8 * n % 6 = 0 then 0 else 1) := by
  unfold sextetCount
  obtain ⟨k, hk | hk | hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 :=
    ⟨n / 3, by omega⟩ <;>
  · subst hk
    refine ⟨by omega, by omega, by omega, ?_⟩
    split <;> omega

theorem b64Value_b64Char (url : Bool) : ∀ v : Nat, v < 64 → b64Value url (b64Char url v) = v := by
  cases url <;> decide

theorem b64Value_pad (url : Bool) : b64Value url 61 = 255 := by
  cases url <;> simp [b64Value]

theorem b64Char_range' (url : Bool) : ∀ v : Nat, v < 64 → 0 < b64Char url v ∧ b64Char url v < 128 := by
  cases url <;> decide

theorem b64Encode_length (variant : Int) (bytes : List Int) :
    (b64Encode variant bytes).length = b64Length variant bytes.length := by
  simp [b64Encode, b64Length, sextets]

theorem b64Encode_getD_group (variant : Int) (bytes : List Int) {i : Nat}
    (h : i < sextetCount bytes.length) :
    (b64Encode variant bytes).getD i 0 = b64Char (urlsafe variant) (sextet bytes i) := by
  unfold b64Encode
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [sextets_length]; exact h)]
  simp [sextets, h]

theorem b64Encode_getD_pad (variant : Int) (bytes : List Int) {i : Nat}
    (h0 : sextetCount bytes.length ≤ i) (h1 : i < b64Length variant bytes.length) :
    (b64Encode variant bytes).getD i 0 = 61 := by
  unfold b64Encode
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [sextets_length]; exact h0)]
  simp only [List.length_map, sextets_length, List.getElem?_replicate]
  simp only [b64Length] at h1
  rw [if_pos (by omega)]; rfl

theorem getD_map_range {f : Nat → Int} {n i : Nat} (h : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem sextet_0 (bytes : List Int) (k : Nat) :
    sextet bytes (4 * k) = (byteAt bytes (3 * k) * 256 + byteAt bytes (3 * k + 1)) / 2 ^ 10 % 64 := by
  unfold sextet
  rw [show 6 * (4 * k) / 8 = 3 * k by omega, show 6 * (4 * k) % 8 = 0 by omega]

theorem sextet_1 (bytes : List Int) (k : Nat) :
    sextet bytes (4 * k + 1) = (byteAt bytes (3 * k) * 256 + byteAt bytes (3 * k + 1)) / 2 ^ 4 % 64 := by
  unfold sextet
  rw [show 6 * (4 * k + 1) / 8 = 3 * k by omega, show 6 * (4 * k + 1) % 8 = 6 by omega]

theorem sextet_2 (bytes : List Int) (k : Nat) :
    sextet bytes (4 * k + 2) =
      (byteAt bytes (3 * k + 1) * 256 + byteAt bytes (3 * k + 2)) / 2 ^ 6 % 64 := by
  unfold sextet
  rw [show 6 * (4 * k + 2) / 8 = 3 * k + 1 by omega, show 6 * (4 * k + 2) % 8 = 4 by omega]

theorem sextet_3 (bytes : List Int) (k : Nat) :
    sextet bytes (4 * k + 3) =
      (byteAt bytes (3 * k + 2) * 256 + byteAt bytes (3 * k + 3)) / 2 ^ 8 % 64 := by
  unfold sextet
  rw [show 6 * (4 * k + 3) / 8 = 3 * k + 2 by omega, show 6 * (4 * k + 3) % 8 = 2 by omega]

theorem byteOfSextets_sextets {bytes : List Int} {index : Nat} (valid : ByteString bytes)
    (inside : index < bytes.length) :
    byteOfSextets (sextets bytes) index = byteAt bytes index := by
  have hlt : 8 * index / 6 + 1 < sextetCount bytes.length := by unfold sextetCount; omega
  unfold byteOfSextets sextets
  simp only
  rw [getD_map_range hlt, getD_map_range (by omega)]
  obtain ⟨k, hk | hk | hk⟩ : ∃ k, index = 3 * k ∨ index = 3 * k + 1 ∨ index = 3 * k + 2 :=
    ⟨index / 3, by omega⟩ <;> subst hk
  · rw [show 8 * (3 * k) / 6 = 4 * k by omega, show 8 * (3 * k) % 6 = 0 by omega,
      sextet_0, sextet_1]
    have := byteAt_range valid (3 * k); have := byteAt_range valid (3 * k + 1)
    simp only [Nat.sub_zero, Int.reducePow]; omega
  · rw [show 8 * (3 * k + 1) / 6 = 4 * k + 1 by omega, show 8 * (3 * k + 1) % 6 = 2 by omega,
      sextet_1, sextet_2]
    have := byteAt_range valid (3 * k); have := byteAt_range valid (3 * k + 1)
    have := byteAt_range valid (3 * k + 2)
    simp only [Nat.reduceSub, Int.reducePow]; omega
  · rw [show 8 * (3 * k + 2) / 6 = 4 * k + 2 by omega, show 8 * (3 * k + 2) % 6 = 4 by omega,
      sextet_2, sextet_3]
    have := byteAt_range valid (3 * k + 1); have := byteAt_range valid (3 * k + 2)
    have := byteAt_range valid (3 * k + 3)
    simp only [Nat.reduceSub, Int.reducePow]; omega

theorem takeWhile_map_append_pad (url : Bool) (groups : List Int)
    (range : ∀ g ∈ groups, 0 ≤ g ∧ g < 64) (p : Nat) :
    (groups.map (b64Char url) ++ List.replicate p 61).takeWhile
        (fun c => b64Value url c != 255) = groups.map (b64Char url) := by
  induction groups with
  | nil =>
    cases p with
    | zero => rfl
    | succ k =>
      simp only [List.map_nil, List.nil_append, List.replicate_succ, List.takeWhile_cons,
        b64Value_pad]
      simp
  | cons g rest ih =>
    have hg := range g (List.mem_cons_self ..)
    have hr : ∀ g ∈ rest, 0 ≤ g ∧ g < 64 := fun v hv => range v (List.mem_cons_of_mem _ hv)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hg.1
    have hv := b64Value_b64Char url k (by omega)
    rw [← hk] at hv
    simp only [List.map_cons, List.cons_append, List.takeWhile_cons, hv, ih hr]
    have : (g != 255) = true := by simp; omega
    rw [if_pos this]

theorem b64Decode_b64Encode {bytes : List Int} (variant : Int) (valid : ByteString bytes) :
    b64Decode variant (b64Encode variant bytes) = some bytes := by
  have hrange : ∀ g ∈ sextets bytes, 0 ≤ g ∧ g < 64 := by
    intro g hg
    simp only [sextets, List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    exact sextet_range bytes i
  have hgroups : ((b64Encode variant bytes).takeWhile
      (fun c => b64Value (urlsafe variant) c != 255)).map (b64Value (urlsafe variant))
        = sextets bytes := by
    unfold b64Encode
    rw [takeWhile_map_append_pad _ _ hrange, List.map_map]
    conv => rhs; rw [← List.map_id (sextets bytes)]
    apply List.map_congr_left
    intro g hg
    have := hrange g hg
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le this.1
    have hv := b64Value_b64Char (urlsafe variant) k (by omega)
    rw [← hk] at hv
    exact hv
  have hlen : 3 * (sextets bytes).length / 4 = bytes.length := by
    simp only [sextets, List.length_map, List.length_range]
    exact (sextetCount_facts _).1
  have hbytes : (List.range (3 * (sextets bytes).length / 4)).map
      (byteOfSextets (sextets bytes)) = bytes := by
    rw [hlen]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [byteOfSextets_sextets valid h2]
    simp [byteAt, h2]
  unfold b64Decode
  simp only []
  rw [hgroups, hbytes]
  simp

def regionL (m : List Int) (base len : Int) : List Int := (m.drop base.toNat).take len.toNat

theorem region_eq (γ : Globals) (base len : Int) :
    region γ base len = regionL (memory γ) base len := rfl

theorem regionL_set_out {m : List Int} {i : Nat} {v base len : Int}
    (h : i < base.toNat ∨ base.toNat + len.toNat ≤ i) :
    regionL (m.set i v) base len = regionL m base len := by
  unfold regionL
  rw [List.drop_set]
  split
  · rfl
  · rw [List.take_set_of_le (by omega)]

theorem regionL_writeBlock_out {m c : List Int} {b base len : Int}
    (fits : b.toNat + c.length ≤ m.length)
    (h : b.toNat + c.length ≤ base.toNat ∨ base.toNat + len.toNat ≤ b.toNat) :
    regionL (writeBlock m b c) base len = regionL m base len := by
  unfold regionL
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · next hi =>
    unfold writeBlock
    rcases h with h | h
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      simp only [List.length_append, List.length_take]
      congr 1
      omega
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt (by omega)]
  · rfl

theorem regionL_writeBlock_self {m c : List Int} {b : Int} {k : Nat}
    (fits : b.toNat + c.length ≤ m.length) (hk : k ≤ c.length) :
    regionL (writeBlock m b c) b k = c.take k := by
  have lengthTake : (m.take b.toNat).length = b.toNat := by
    simp only [List.length_take]; omega
  simp only [regionL, writeBlock, Int.toNat_natCast]
  rw [List.append_assoc, List.drop_left' lengthTake, List.take_append_of_le_length hk]

theorem cstring_unique {γ : Globals} {s a b : Int} (ha : CString γ s a) (hb : CString γ s b) :
    a = b := by
  obtain ⟨_, ha0, _, hanz, haz⟩ := ha
  obtain ⟨_, hb0, _, hbnz, hbz⟩ := hb
  rcases Int.lt_trichotomy a b with h | h | h
  · exact absurd haz (hbnz a ha0 h)
  · exact h
  · exact absurd hbz (hanz b hb0 h)

/-- A string written at `s`, then its NUL. -/
theorem cstring_block {γ : Globals} {m0 c rest : List Int} {s : Int}
    (hm : memory γ = writeBlock m0 s (c ++ [0] ++ rest)) (hs : 0 ≤ s)
    (fits : s.toNat + (c ++ [0] ++ rest).length ≤ m0.length)
    (hnz : ∀ k, k < c.length → 0 < c.getD k 0 ∧ c.getD k 0 < 256) :
    CString γ s c.length := by
  have hlen : (memory γ).length = m0.length := by rw [hm, writeBlock_length fits]
  have hread : ∀ k : Nat, k < (c ++ [0] ++ rest).length →
      cell γ (s + k) = (c ++ [0] ++ rest).getD k 0 := by
    intro k hk
    simp only [cell]
    rw [hm, show (s + (k : Int)).toNat = s.toNat + k by omega, getD_writeBlock_inside fits hk]
  simp only [List.length_append, List.length_singleton] at fits
  refine ⟨hs, by omega, by omega, fun off h0 h1 => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hread k (by simp; omega), norm8]
    have : (c ++ [0] ++ rest).getD k 0 = c.getD k 0 := by
      simp only [List.getD_eq_getElem?_getD, List.append_assoc]
      rw [List.getElem?_append_left (by omega)]
    rw [this]
    have := hnz k (by omega)
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · rw [hread c.length (by simp), norm8]
    simp [List.getD_eq_getElem?_getD]

theorem b64Encode_chars (variant : Int) (bytes : List Int) :
    ∀ k, k < (b64Encode variant bytes).length →
      0 < (b64Encode variant bytes).getD k 0 ∧ (b64Encode variant bytes).getD k 0 < 256 := by
  intro k hk
  rw [b64Encode_length] at hk
  by_cases h : k < sextetCount bytes.length
  · rw [b64Encode_getD_group _ _ h]
    obtain ⟨h0, h1⟩ := sextet_range bytes k
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hm] at h1 ⊢
    have := b64Char_range' (urlsafe variant) m (by omega)
    omega
  · rw [b64Encode_getD_pad _ _ (by omega) hk]; decide

theorem hexChar_range {n : Int} (h0 : 0 ≤ n) (h1 : n < 16) : 0 < hexChar n ∧ hexChar n < 256 := by
  unfold hexChar; split <;> omega

theorem hexEncode_chars {bytes : List Int} (valid : ByteString bytes) :
    ∀ k, k < (hexEncode bytes).length →
      0 < (hexEncode bytes).getD k 0 ∧ (hexEncode bytes).getD k 0 < 256 := by
  induction bytes with
  | nil => intro k hk; simp [hexEncode] at hk
  | cons b t ih =>
    intro k hk
    have hb := valid b (List.mem_cons_self ..)
    have ht : ByteString t := fun v hv => valid v (List.mem_cons_of_mem _ hv)
    match k with
    | 0 => simp only [hexEncode, List.getD_cons_zero]; exact hexChar_range (by omega) (by omega)
    | 1 =>
      simp only [hexEncode, List.getD_cons_succ, List.getD_cons_zero]
      exact hexChar_range (by omega) (by omega)
    | k + 2 =>
      simp only [hexEncode, List.getD_cons_succ]
      exact ih ht k (by simp only [hexEncode, List.length_cons] at hk; omega)

theorem main_ok : ProgramWp Γ SodiumMain.spec SodiumMain.program := by
  refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  obtain ⟨gv, arrs0, rfl, -⟩ := hentry
  simp only [SodiumMain.spec, roundTrip, ProgramSpec.toSpec, roundTripPre] at hpre
  obtain ⟨hcap, hbytes, hn0, hn1, hv, hb64cap, hhexcap, harena, rbin, rb64, rb64o, rhex, rhexo, rlp,
    hdis⟩ := hpre
  show WpD P.table Γ roundTripProgramMain (fun e => roundTripPost _ e.state.glob) _
  -- the pairwise disjointness, one fact per pair (kept folded)
  obtain ⟨hd1, hd2, hd3, hd4, hd5, -⟩ := hdis
  have d_bin_b64 := hd1 _ (List.mem_cons_self ..)
  have d_bin_b64o := hd1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have d_bin_hex := hd1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have d_bin_hexo := hd1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have d_bin_lp := hd1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have d_b64_b64o := hd2 _ (List.mem_cons_self ..)
  have d_b64_hex := hd2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have d_b64_hexo := hd2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have d_b64_lp := hd2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have d_b64o_hex := hd3 _ (List.mem_cons_self ..)
  have d_b64o_hexo := hd3 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have d_b64o_lp := hd3 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have d_hex_hexo := hd4 _ (List.mem_cons_self ..)
  have d_hex_lp := hd4 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have d_hexo_lp := hd5 _ (List.mem_cons_self ..)
  clear hd1 hd2 hd3 hd4 hd5
  dsimp only at d_bin_b64 d_bin_b64o d_bin_hex d_bin_hexo d_bin_lp d_b64_b64o d_b64_hex d_b64_hexo d_b64_lp d_b64o_hex d_b64o_hexo d_b64o_lp d_hex_hexo d_hex_lp d_hexo_lp
  simp only [RegionBefore, RegionValid, memory] at rbin rb64 rb64o rhex rhexo rlp hcap
  simp only [Int.ofNat_eq_natCast] at hcap
  have hn1' : gv "rt_bin_len" < 9223372036854775807 := by simp only [SIZE_MAX] at hn1; omega
  clear hn1
  have hBL := encodedLenMacro_eq hv ⟨hn0, by omega⟩ (by simp only [SIZE_MAX]; omega)
  rw [← hb64cap] at hBL
  have hBLb : b64Length (gv "rt_variant") (gv "rt_bin_len").toNat ≤
      4 * (gv "rt_bin_len").toNat / 3 + 4 := by
    simp only [b64Length, sextetCount, padLength]; split <;> omega
  have hxl := region_length (state := { vars := gv, arrs := arrs0 }) (base := gv "rt_bin")
    (length := gv "rt_bin_len") ⟨rbin.2.1.1, hn0, rbin.2.1.2.2⟩
  simp only [region_eq, memory] at hbytes hxl
  generalize hx : regionL (arrs0 "mem") (gv "rt_bin") (gv "rt_bin_len") = x at hbytes hxl
  unfold roundTripProgramMain
  wp_call
  case pre => simp only [ArenaReset.spec]; exact ⟨by omega, by omega⟩
  case post =>
  rintro γ1 rfl
  wp_eval [Globals.setVar, withMemory, Globals.putArr]
  wp_call
  case pre => exact ⟨hv, ⟨hn0, by omega⟩, by simp only [SIZE_MAX]; omega⟩
  case post =>
  rintro e1 γ2 ⟨rfl, rfl⟩
  wp_step
  wp_eval [Globals.setVar, withMemory, Globals.putArr]
  wp_call
  case pre =>
    simp only [Bin2base64.spec, RegionValid, region_eq, memory, hx]
    wp_eval
    exact ⟨hv, ⟨hn0, by omega⟩, by simp only [SIZE_MAX]; omega, by omega, ⟨by omega, by omega⟩,
      ⟨by omega, hn0, by omega⟩, ⟨by omega, by omega, by omega⟩, d_bin_b64, by rw [hx]; exact hbytes⟩
  case post =>
  rintro v3 γ3 ⟨rfl, rfl⟩
  wp_step
  wp_eval [Globals.setVar, withMemory, Globals.putArr, memory, region_eq, hx]
  have hE : (b64Encode (gv "rt_variant") x).length =
      b64Length (gv "rt_variant") (gv "rt_bin_len").toNat := by
    rw [b64Encode_length, hxl]
  have hrep : (gv "rt_b64_cap").toNat - b64Length (gv "rt_variant") (gv "rt_bin_len").toNat = 1 := by
    omega
  simp only [hrep, List.replicate_one]
  have hEc := b64Encode_chars (gv "rt_variant") x
  have hdec := b64Decode_b64Encode (gv "rt_variant") hbytes
  generalize b64Encode (gv "rt_variant") x = E at hE hEc hdec ⊢
  have fits1 : (gv "rt_b64").toNat + (E ++ [0]).length ≤ (arrs0 "mem").length := by
    simp only [List.length_append, List.length_singleton]; omega
  have hlen1 := writeBlock_length fits1
  have hbin1 : regionL (writeBlock (arrs0 "mem") (gv "rt_b64") (E ++ [0])) (gv "rt_bin")
      (gv "rt_bin_len") = x := by
    have h : (gv "rt_b64").toNat + (E ++ [0]).length ≤ (gv "rt_bin").toNat ∨
        (gv "rt_bin").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_b64").toNat := by
      unfold Disjoint at d_bin_b64; simp only [List.length_append, List.length_singleton]; omega
    rw [regionL_writeBlock_out fits1 h, hx]
  have hb64r1 : regionL (writeBlock (arrs0 "mem") (gv "rt_b64") (E ++ [0])) (gv "rt_b64")
      (E.length : Int) = E := by
    rw [regionL_writeBlock_self fits1 (by simp)]; simp
  have hcs1 : ∀ γ : Globals, memory γ = writeBlock (arrs0 "mem") (gv "rt_b64") (E ++ [0]) →
      CString γ (gv "rt_b64") E.length := by
    intro γ hγ
    exact cstring_block (rest := []) (by rw [hγ, List.append_nil]) (by omega)
      (by simp only [List.append_nil]; exact fits1) hEc
  generalize writeBlock (arrs0 "mem") (gv "rt_b64") (E ++ [0]) = M1 at hlen1 hbin1 hb64r1 hcs1 ⊢
  wp_call
  case pre =>
    exact ⟨_, hcs1 _ rfl, by omega⟩
  case post =>
  rintro r4 γ4 ⟨hcs4, rfl⟩
  obtain rfl := cstring_unique hcs4 (hcs1 _ rfl)
  clear hcs4
  wp_step
  wp_eval [Globals.setVar, withMemory, Globals.putArr, memory, region_eq]
  wp_call
  case pre =>
    simp only [Base642bin.spec, RegionValid, region_eq, memory, ArenaRoom]
    wp_eval
    simp only [Int.ofNat_eq_natCast, hb64r1, hlen1]
    refine ⟨hv, by omega, ⟨hn0, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega, x, hdec, by omega,
      ⟨by omega, by omega, by omega⟩, by omega, ?_⟩
    simp [PairwiseDisjoint]
    unfold Disjoint at d_b64_b64o d_b64o_lp d_b64_lp ⊢
    omega
  case post =>
  rintro r5 γ5 ⟨bytes, hdec5, rfl, rfl⟩
  simp only [region_eq, memory] at hdec5
  wp_eval [hb64r1] at hdec5
  rw [hdec] at hdec5
  obtain rfl := Option.some.inj hdec5
  clear hdec5
  wp_step
  wp_eval [Globals.setVar, withMemory, Globals.putArr, memory]
  have fits2 : (gv "rt_b64_out").toNat + x.length ≤ M1.length := by omega
  have hlen2 := writeBlock_length fits2
  have hnx : gv "rt_bin_len" = (x.length : Int) := by omega
  refine WpD.gassign_seq (v := (x.length : Int)) ?_ ?_
  · wp_eval
    rw [hlen2]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [if_neg (by omega), if_pos (by omega)]
  wp_eval [Globals.setVar, withMemory, Globals.putArr, memory]
  have hlen2' : (((writeBlock M1 (gv "rt_b64_out") x).set (gv "rt_len_ptr").toNat (x.length : Int)).set
      (gv "rt_arena_base").toNat (E.length : Int)).length = (arrs0 "mem").length := by
    simp only [List.length_set, hlen2, hlen1]
  have hbin2 : regionL (((writeBlock M1 (gv "rt_b64_out") x).set (gv "rt_len_ptr").toNat
      (x.length : Int)).set (gv "rt_arena_base").toNat (E.length : Int)) (gv "rt_bin") (gv "rt_bin_len")
      = x := by
    have h1 : (gv "rt_b64_out").toNat + x.length ≤ (gv "rt_bin").toNat ∨
        (gv "rt_bin").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_b64_out").toNat := by
      unfold Disjoint at d_bin_b64o; omega
    have h2 : (gv "rt_len_ptr").toNat < (gv "rt_bin").toNat ∨
        (gv "rt_bin").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_len_ptr").toNat := by
      unfold Disjoint at d_bin_lp; omega
    rw [regionL_set_out (by omega), regionL_set_out h2, regionL_writeBlock_out fits2 h1, hbin1]
  have hb64o2 : regionL (((writeBlock M1 (gv "rt_b64_out") x).set (gv "rt_len_ptr").toNat
      (x.length : Int)).set (gv "rt_arena_base").toNat (E.length : Int)) (gv "rt_b64_out")
      (gv "rt_bin_len") = x := by
    have h2 : (gv "rt_len_ptr").toNat < (gv "rt_b64_out").toNat ∨
        (gv "rt_b64_out").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_len_ptr").toNat := by
      unfold Disjoint at d_b64o_lp; omega
    rw [regionL_set_out (by omega), regionL_set_out h2, hnx, regionL_writeBlock_self fits2 (Nat.le_refl _),
      List.take_length]
  generalize ((writeBlock M1 (gv "rt_b64_out") x).set (gv "rt_len_ptr").toNat (x.length : Int)).set
      (gv "rt_arena_base").toNat (E.length : Int) = M2 at hlen2' hbin2 hb64o2 ⊢
  wp_call
  case pre =>
    simp only [Bin2hex.spec, RegionValid, region_eq, memory]
    wp_eval
    simp only [hbin2, hlen2']
    refine ⟨hn0, by simp only [SIZE_MAX]; omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, hn0, by omega⟩,
      ⟨by omega, by omega, by omega⟩, by rw [← hhexcap]; exact d_bin_hex, hbytes⟩
  case post =>
  rintro r6 γ6 ⟨rfl, rfl⟩
  wp_step
  wp_eval [Globals.setVar, withMemory, Globals.putArr, memory, region_eq, hbin2]
  have hH := hexEncode_length x
  have hHc := hexEncode_chars hbytes
  have hhdec := hexDecode_hexEncode hbytes
  generalize hexEncode x = H at hH hHc hhdec ⊢
  have fits3 : (gv "rt_hex").toNat + (H ++ [0]).length ≤ M2.length := by
    simp only [List.length_append, List.length_singleton]; omega
  have hlen3 := writeBlock_length fits3
  have hbin3 : regionL (writeBlock M2 (gv "rt_hex") (H ++ [0])) (gv "rt_bin") (gv "rt_bin_len") = x := by
    have h : (gv "rt_hex").toNat + (H ++ [0]).length ≤ (gv "rt_bin").toNat ∨
        (gv "rt_bin").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_hex").toNat := by
      unfold Disjoint at d_bin_hex; simp only [List.length_append, List.length_singleton]; omega
    rw [regionL_writeBlock_out fits3 h, hbin2]
  have hb64o3 : regionL (writeBlock M2 (gv "rt_hex") (H ++ [0])) (gv "rt_b64_out") (gv "rt_bin_len")
      = x := by
    have h : (gv "rt_hex").toNat + (H ++ [0]).length ≤ (gv "rt_b64_out").toNat ∨
        (gv "rt_b64_out").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_hex").toNat := by
      unfold Disjoint at d_b64o_hex; simp only [List.length_append, List.length_singleton]; omega
    rw [regionL_writeBlock_out fits3 h, hb64o2]
  have hhexr3 : regionL (writeBlock M2 (gv "rt_hex") (H ++ [0])) (gv "rt_hex") (H.length : Int) = H := by
    rw [regionL_writeBlock_self fits3 (by simp)]; simp
  have hcs3 : ∀ γ : Globals, memory γ = writeBlock M2 (gv "rt_hex") (H ++ [0]) →
      CString γ (gv "rt_hex") H.length := by
    intro γ hγ
    exact cstring_block (rest := []) (by rw [hγ, List.append_nil]) (by omega)
      (by simp only [List.append_nil]; exact fits3) hHc
  generalize writeBlock M2 (gv "rt_hex") (H ++ [0]) = M3 at hlen3 hbin3 hb64o3 hhexr3 hcs3 ⊢
  wp_call
  case pre =>
    exact ⟨_, hcs3 _ rfl, by omega⟩
  case post =>
  rintro r7 γ7 ⟨hcs7, rfl⟩
  obtain rfl := cstring_unique hcs7 (hcs3 _ rfl)
  clear hcs7
  wp_step
  wp_eval [Globals.setVar, withMemory, Globals.putArr, memory, region_eq]
  wp_call
  case pre =>
    simp only [Hex2bin.spec, RegionValid, region_eq, memory]
    wp_eval
    simp only [Int.ofNat_eq_natCast, hhexr3, hlen3, hlen2']
    refine ⟨by omega, ⟨hn0, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega⟩, x, hhdec, by omega, ⟨by omega, by omega, by omega⟩, ?_⟩
    simp [PairwiseDisjoint]
    unfold Disjoint at d_hex_hexo d_hexo_lp d_hex_lp ⊢
    omega
  case post =>
  rintro r8 γ8 ⟨bytes, hdec8, rfl, rfl⟩
  simp only [region_eq, memory] at hdec8
  wp_eval [hhexr3] at hdec8
  rw [hhdec] at hdec8
  obtain rfl := Option.some.inj hdec8
  clear hdec8
  wp_step
  wp_eval [Globals.setVar, withMemory, Globals.putArr, memory]
  have fits4 : (gv "rt_hex_out").toNat + x.length ≤ M3.length := by omega
  have hlen4 := writeBlock_length fits4
  refine WpD.gassign (v := (x.length : Int)) ?_ ?_
  · wp_eval
    rw [hlen4]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [if_pos (by omega)]
  simp only [roundTripPost, region_eq, memory]
  wp_eval [Globals.setVar, withMemory, Globals.putArr, memory]
  rw [hx]
  have hlp_b64o : (gv "rt_len_ptr").toNat < (gv "rt_b64_out").toNat ∨
      (gv "rt_b64_out").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_len_ptr").toNat := by
    unfold Disjoint at d_b64o_lp; omega
  have hlp_hexo : (gv "rt_len_ptr").toNat < (gv "rt_hex_out").toNat ∨
      (gv "rt_hex_out").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_len_ptr").toNat := by
    unfold Disjoint at d_hexo_lp; omega
  have hlp_bin : (gv "rt_len_ptr").toNat < (gv "rt_bin").toNat ∨
      (gv "rt_bin").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_len_ptr").toNat := by
    unfold Disjoint at d_bin_lp; omega
  have hhexo_b64o : (gv "rt_hex_out").toNat + x.length ≤ (gv "rt_b64_out").toNat ∨
      (gv "rt_b64_out").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_hex_out").toNat := by
    unfold Disjoint at d_b64o_hexo; omega
  have hhexo_bin : (gv "rt_hex_out").toNat + x.length ≤ (gv "rt_bin").toNat ∨
      (gv "rt_bin").toNat + (gv "rt_bin_len").toNat ≤ (gv "rt_hex_out").toNat := by
    unfold Disjoint at d_bin_hexo; omega
  refine ⟨by omega, hnx.symm, ?_, by omega, hnx.symm, ?_, ?_⟩
  · rw [regionL_set_out hlp_b64o, regionL_writeBlock_out fits4 hhexo_b64o, hb64o3]
  · rw [regionL_set_out hlp_hexo, hnx, regionL_writeBlock_self fits4 (Nat.le_refl _), List.take_length]
  · rw [regionL_set_out hlp_bin, regionL_writeBlock_out fits4 hhexo_bin, hbin3]


end SodiumRef

theorem sodiumMain_ok :
    LHL.WP.ProgramWp (specContracts LHL.Bench.ClibMain.SodiumMain.program.table Sodium.Specs.contractTable) LHL.Bench.ClibMain.SodiumMain.spec LHL.Bench.ClibMain.SodiumMain.program :=
  SodiumRef.main_ok
