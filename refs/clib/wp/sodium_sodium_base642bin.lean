/-! Reference proof for `sodium_sodium_base642bin` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem norm8 (x : Int) : BV.norm 8 x = x % 256 := Lib.val_ofVal

/-- Close a goal about one byte `b` (`0 ≤ b < 256` by `omega`) by
    checking the 256 values in the kernel. -/
theorem byte_forall {P : Int → Prop} (h : ∀ n : Nat, n < 256 → P n) :
    ∀ b : Int, 0 ≤ b → b < 256 → P b := by
  intro b h0 h1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact h n (by omega)

syntax "byte_dec " term : tactic
macro_rules
  | `(tactic| byte_dec $b) => `(tactic| (
      have h0 : 0 ≤ $b := by omega
      have h1 : $b < 256 := by omega
      revert h0 h1
      generalize $b = bb
      revert bb
      refine byte_forall ?_
      decide +kernel))

theorem getD_region {state : Globals} {base length : Int} {offset : Nat}
    (valid : RegionValid state base length) (inside : (offset : Int) < length) :
    (region state base length).getD offset 0 = cell state (base + offset) := by
  obtain ⟨hb, hl, hfit⟩ := valid
  unfold region cell
  have hoff : offset < length.toNat := by omega
  have hidx : (base + offset).toNat = base.toNat + offset := by omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hoff, List.getElem?_drop]

theorem getD_writeBlock_outside {contents cells : List Int} {base : Int} {address : Nat}
    (fits : base.toNat + cells.length ≤ contents.length)
    (outside : address < base.toNat ∨ base.toNat + cells.length ≤ address) :
    (writeBlock contents base cells).getD address 0 = contents.getD address 0 := by
  unfold writeBlock
  simp only [List.getD_eq_getElem?_getD]
  rcases outside with h | h
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    simp only [List.length_append, List.length_take]
    congr 2
    omega

theorem region_length {state : Globals} {base length : Int}
    (valid : RegionValid state base length) :
    (region state base length).length = length.toNat := by
  obtain ⟨_, _, hfit⟩ := valid
  simp only [region, List.length_take, List.length_drop]
  omega

theorem memory_withMemory (state : Globals) (c : List Int) : memory (withMemory state c) = c := by
  simp [memory, withMemory, Globals.putArr, upd]

theorem withMemory_withMemory (state : Globals) (c d : List Int) :
    withMemory (withMemory state c) d = withMemory state d := by
  simp [withMemory, Globals.putArr, Lib.upd_upd_same]

theorem writeBlock_length {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem writeBlock_snoc {contents cells : List Int} {base value : Int}
    (inside : base.toNat + cells.length < contents.length) :
    (writeBlock contents base cells).set (base.toNat + cells.length) value =
      writeBlock contents base (cells ++ [value]) := by
  have prefixLength : (contents.take base.toNat ++ cells).length = base.toNat + cells.length := by
    simp only [List.length_append, List.length_take]; omega
  unfold writeBlock
  have split : contents.drop (base.toNat + cells.length) =
      contents[base.toNat + cells.length] :: contents.drop (base.toNat + cells.length + 1) :=
    List.drop_eq_getElem_cons inside
  rw [List.set_append_right _ _ (by omega), prefixLength, Nat.sub_self, split,
    List.set_cons_zero, List.length_append, List.length_singleton, ← Nat.add_assoc]
  simp

theorem writeBlock_nil (contents : List Int) (base : Int) (h : base.toNat ≤ contents.length) :
    writeBlock contents base [] = contents := by
  simp [writeBlock, List.take_append_drop]

theorem byteString_getD {bytes : List Int} (valid : ByteString bytes) (n : Nat) :
    0 ≤ bytes.getD n 0 ∧ bytes.getD n 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bytes[n]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    exact valid v (List.mem_of_getElem? h)

theorem take_succ_getD {l : List Int} {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k 0] := by
  rw [List.getD_eq_getElem?_getD]; exact Lib.take_succ_getD h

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

theorem b64Decode_spec {variant : Int} {text bytes : List Int}
    (decodes : b64Decode variant text = some bytes) :
    text = b64Encode variant bytes ∧ ByteString bytes := by
  unfold b64Decode at decodes
  simp only at decodes
  split at decodes
  · rename_i h
    cases decodes
    refine ⟨h.symm, ?_⟩
    intro value hv
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨i, -, rfl⟩ := hv
    unfold byteOfSextets
    exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  · cases decodes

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

theorem decAcc_step {bytes : List Int} {i : Nat} {acc : Int} (valid : ByteString bytes)
    (index : i < sextetCount bytes.length) (accNonneg : 0 ≤ acc)
    (pending : acc % 2 ^ (6 * i % 8) = byteAt bytes (3 * i / 4) / 2 ^ (8 - 6 * i % 8)) :
    (8 ≤ 6 * i % 8 + 6 →
        (acc * 64 % 2 ^ 32 + sextet bytes i) % 2 ^ 32 / 2 ^ (6 * i % 8 + 6 - 8) % 256 =
          byteAt bytes (3 * i / 4)) ∧
      (acc * 64 % 2 ^ 32 + sextet bytes i) % 2 ^ 32 % 2 ^ (6 * (i + 1) % 8) =
        byteAt bytes (3 * (i + 1) / 4) / 2 ^ (8 - 6 * (i + 1) % 8) := by
  obtain ⟨b0, b1⟩ := byteAt_range valid (3 * i / 4)
  obtain ⟨c0, c1⟩ := byteAt_range valid (3 * i / 4 + 1)
  obtain ⟨d0, d1⟩ := sextet_range bytes i
  have hs : sextet bytes i =
      (byteAt bytes (3 * i / 4) * 256 + byteAt bytes (3 * i / 4 + 1)) / 2 ^ (10 - 6 * i % 8) % 64 := by
    unfold sextet; rw [show 6 * i / 8 = 3 * i / 4 by omega]
  refine ⟨?_, ?_⟩
  · intro h8
    rw [hs] at d0 d1 ⊢
    have hk : 6 * i % 8 = 2 ∨ 6 * i % 8 = 4 ∨ 6 * i % 8 = 6 := by omega
    rcases hk with hk | hk | hk <;> rw [hk] at pending d0 d1 ⊢ <;>
      simp only [Nat.reduceAdd, Nat.reduceSub, Int.reducePow] at pending d0 d1 ⊢ <;> omega
  · rw [hs] at d0 d1 ⊢
    have hk : (6 * i % 8 = 0 ∧ 6 * (i + 1) % 8 = 6 ∧ 3 * (i + 1) / 4 = 3 * i / 4) ∨
        (6 * i % 8 = 6 ∧ 6 * (i + 1) % 8 = 4 ∧ 3 * (i + 1) / 4 = 3 * i / 4 + 1) ∨
        (6 * i % 8 = 4 ∧ 6 * (i + 1) % 8 = 2 ∧ 3 * (i + 1) / 4 = 3 * i / 4 + 1) ∨
        (6 * i % 8 = 2 ∧ 6 * (i + 1) % 8 = 0 ∧ 3 * (i + 1) / 4 = 3 * i / 4 + 1) := by
      have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr
      · exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    rcases hk with ⟨ha, hb, hn⟩ | ⟨ha, hb, hn⟩ | ⟨ha, hb, hn⟩ | ⟨ha, hb, hn⟩ <;>
      rw [ha] at pending d0 d1 ⊢ <;> rw [hb, hn] <;>
      simp only [Nat.reduceSub, Int.reducePow, Int.pow_zero] at pending d0 d1 ⊢ <;> omega

/-- The locals the decoder's loop does not write. -/
def DecFix (bin binMax b64 b64Len lenPtr variant r : Int) (url : Bool) (τ : State) : Prop :=
  τ.loc "bin" = bin ∧ τ.loc "bin_maxlen" = binMax ∧ τ.loc "b64" = b64 ∧
    τ.loc "b64_len" = b64Len ∧ τ.loc "ignore" = 0 ∧ τ.loc "bin_len" = lenPtr ∧
    τ.loc "b64_end" = 0 ∧ τ.loc "variant" = variant ∧ τ.loc "mark" = r ∧
    τ.loc "b64_pos_p" = r ∧ τ.loc "is_urlsafe" = (if url then 4 else 0) ∧ τ.loc "ret" = 0

/-- The character map of the decoder (codecs.c:300-303). -/
theorem decChar_ok (url : Bool) (σ : State) (hu : σ.loc "is_urlsafe" = if url then 4 else 0) :
    WpD P.table Γ (IF (V "is_urlsafe" !=? 0) ("d" ::= CALL "b64_urlsafe_char_to_byte" [V "c"])
        ("d" ::= CALL "b64_char_to_byte" [V "c"]))
      (okOnly fun τ => τ = σ.updLocal "d" (b64Value url (BV.norm 8 (σ.loc "c")))) σ := by
  cases url
  · refine WpD.ite_false (by wp_eval [hu]) ?_
    wp_call
    case pre => trivial
    case post =>
      rintro v γ' ⟨rfl, rfl⟩
      rfl
  · refine WpD.ite_true (by wp_eval [hu]) ?_
    wp_call
    case pre => trivial
    case post =>
      rintro v γ' ⟨rfl, rfl⟩
      rfl

theorem land255 (a : Int) (h : 0 ≤ a) : ((a.toNat &&& 255 : Nat) : Int) = a % 256 := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem landMask (a : Int) (k : Nat) (h : 0 ≤ a) :
    ((a.toNat &&& (2 ^ k - 1) : Nat) : Int) = a % 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have : (0:Int) < 2 ^ k := Int.pow_pos (by decide)
  rw [Int.natCast_emod, Int.toNat_of_nonneg h]; simp

theorem mask_eval (a : Int) (k : Nat) (hk : k ≤ 4) :
    (((a % 4294967296).toNat &&&
      (((2 : Int) ^ (((k : Nat) : Int) % 4294967296).toNat % 4294967296 - 1) % 4294967296 %
        4294967296).toNat : Nat) : Int) % 4294967296 = a % 2 ^ k := by
  have h1 : ((k : Int) % 4294967296).toNat = k := by omega
  have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hp2 : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hk
  have hp : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by simp
  rw [h1, hp, Int.emod_eq_of_lt (a := ((2 ^ k : Nat) : Int)) (by omega) (by omega),
    Int.emod_emod, Int.emod_eq_of_lt (a := ((2 ^ k : Nat) : Int) - 1) (by omega) (by omega),
    show (((2 ^ k : Nat) : Int) - 1).toNat = 2 ^ k - 1 by omega,
    landMask _ _ (Int.emod_nonneg _ (by decide))]
  have hd : (2 : Int) ^ k ∣ 4294967296 := by
    rw [hp]; exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega : k ≤ 32))
  rw [Int.emod_emod_of_dvd _ hd, hp]
  exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega)) (by
    have := Int.emod_lt_of_pos a (show (0 : Int) < ((2 ^ k : Nat) : Int) by omega); omega)

def decGuard : BExpr := V "brk" ==? 0 &&? BV.ult 64 (A "mem" (V "b64_pos_p")) (V "b64_len")

def decBody : Cmd :=
"c" ::= BV.ashr 32 (BV.shl 32 (BV.cast 8 (A "mem" (V "b64" + A "mem" (V "b64_pos_p")))) 24) 24 ;;
    IF (V "is_urlsafe" !=? 0) (
      "d" ::= CALL "b64_urlsafe_char_to_byte" [V "c"]) (
      "d" ::= CALL "b64_char_to_byte" [V "c"]) ;;
    IF (BV.eq 32 (V "d") 255) (
      "found" ::= 0 ;;
      WHEN (V "ignore" !=? 0) ("found" ::= CALL "strchr" [V "ignore", V "c"]) ;;
      IF (V "ignore" !=? 0 &&? V "found" !=? 0) (
        "mem"⟦V "b64_pos_p"⟧ ::= BV.add 64 (A "mem" (V "b64_pos_p")) 1) (
        "brk" ::= 1)) (
      "acc" ::= BV.add 32 (BV.shl 32 (V "acc") 6) (V "d") ;;
      "acc_len" ::= BV.add 64 (V "acc_len") 6 ;;
      WHEN (BV.ule 64 8 (V "acc_len")) (
        "acc_len" ::= BV.sub 64 (V "acc_len") 8 ;;
        IF (BV.ule 64 (V "bin_maxlen") (V "bin_pos")) (
          G "errno" ::= 34 ;;
          "ret" ::= -1 ;;
          "brk" ::= 1) (
          "mem"⟦V "bin" + V "bin_pos"⟧ ::= BV.cast 8 (BV.band 32 (BV.lshr 32 (V "acc") (V "acc_len")) 255) ;;
          "bin_pos" ::= BV.add 64 (V "bin_pos") 1)) ;;
      WHEN (V "brk" ==? 0) ("mem"⟦V "b64_pos_p"⟧ ::= BV.add 64 (A "mem" (V "b64_pos_p")) 1))

def decEpi : Cmd :=
  IF (BV.ult 64 4 (V "acc_len") ||? !? (BV.eq 32 (BV.band 32 (V "acc") (BV.sub 32 (BV.shl 32 1 (V "acc_len")) 1)) 0)) (
    "ret" ::= -1) (
    WHEN (V "ret" ==? 0 &&? BV.eq 32 (BV.band 32 (V "variant") 2) 0) (
      "ret" ::= CALL "_sodium_base642bin_skip_padding" [V "b64", V "b64_len", V "b64_pos_p", V "ignore", BV.udiv 64 (V "acc_len") 2])) ;;
  IF (V "ret" !=? 0) (
    "bin_pos" ::= BV.lit 64 0) (
    WHEN (V "ignore" !=? 0) (
      "found" ::= 0 ;;
      WHEN (BV.ult 64 (A "mem" (V "b64_pos_p")) (V "b64_len")) (
        "found" ::= CALL "strchr" [V "ignore", BV.ashr 32 (BV.shl 32 (BV.cast 8 (A "mem" (V "b64" + A "mem" (V "b64_pos_p")))) 24) 24]) ;;
      WHILE (BV.ult 64 (A "mem" (V "b64_pos_p")) (V "b64_len") &&? V "found" !=? 0) (
        "mem"⟦V "b64_pos_p"⟧ ::= BV.add 64 (A "mem" (V "b64_pos_p")) 1 ;;
        "found" ::= 0 ;;
        WHEN (BV.ult 64 (A "mem" (V "b64_pos_p")) (V "b64_len")) (
          "found" ::= CALL "strchr" [V "ignore", BV.ashr 32 (BV.shl 32 (BV.cast 8 (A "mem" (V "b64" + A "mem" (V "b64_pos_p")))) 24) 24])))) ;;
  IF (V "b64_end" !=? 0) (
    "mem"⟦V "b64_end"⟧ ::= V "b64" + A "mem" (V "b64_pos_p")) (
    WHEN (!? (BV.eq 64 (A "mem" (V "b64_pos_p")) (V "b64_len"))) (
      G "errno" ::= 22 ;;
      "ret" ::= -1)) ;;
  WHEN (V "bin_len" !=? 0) ("mem"⟦V "bin_len"⟧ ::= V "bin_pos") ;;
  G "heap_top" ::= V "mark" ;;
  RETURN (V "ret")

/-- What the decoder knows about its call. -/
structure DecCtx (γ : Globals) (bin binMax b64 b64Len lenPtr variant r : Int) (bytes : List Int) :
    Prop where
  hv : ValidVariant variant
  hlp : 1 ≤ lenPtr
  hbm0 : 0 ≤ binMax
  hbm1 : binMax < 2 ^ 64
  hl0 : 0 ≤ b64Len
  hl1 : b64Len < 2 ^ 64
  hb64v : 0 ≤ b64 ∧ 0 ≤ b64Len ∧ b64.toNat + b64Len.toNat ≤ (γ.arrs "mem").length
  hlpv : 0 ≤ lenPtr ∧ 0 ≤ 1 ∧ lenPtr.toNat + Int.toNat 1 ≤ (γ.arrs "mem").length
  hbl : (bytes.length : Int) ≤ binMax
  hbinv : 0 ≤ bin ∧ 0 ≤ (bytes.length : Int) ∧
    bin.toNat + (bytes.length : Int).toNat ≤ (γ.arrs "mem").length
  hd1 : Disjoint bin bytes.length b64 b64Len
  hd2 : Disjoint bin bytes.length lenPtr 1
  hd3 : Disjoint b64 b64Len lenPtr 1
  hdec : b64Decode variant (region γ b64 b64Len) = some bytes
  htext : region γ b64 b64Len = b64Encode variant bytes
  hvalid : ByteString bytes
  htl : b64Length variant bytes.length = b64Len.toNat
  hroom : γ.vars "mem_cap" = ((γ.arrs "mem").length : Int) ∧ 0 ≤ r ∧ r + 1 ≤ γ.vars "mem_cap"
  htop1 : b64 + b64Len ≤ r
  htop2 : lenPtr + 1 ≤ r
  htop3 : bin + bytes.length ≤ r
  hht : γ.vars "heap_top" = r

/-- The decoder's loop invariant. -/
def DecInv (γ : Globals) (bin binMax b64 b64Len lenPtr variant r : Int) (bytes : List Int)
    (τ : State) : Prop :=
  DecFix bin binMax b64 b64Len lenPtr variant r (urlsafe variant) τ ∧
    ∃ i : Nat, i ≤ sextetCount bytes.length ∧
      (τ.loc "brk" = 0 ∨ (τ.loc "brk" = 1 ∧ i = sextetCount bytes.length)) ∧
      τ.loc "bin_pos" = (3 * i / 4 : Nat) ∧ τ.loc "acc_len" = (6 * i % 8 : Nat) ∧
      0 ≤ τ.loc "acc" ∧ τ.loc "acc" < 2 ^ 32 ∧
      τ.loc "acc" % 2 ^ (6 * i % 8) = byteAt bytes (3 * i / 4) / 2 ^ (8 - 6 * i % 8) ∧
      τ.glob = withMemory (Globals.setVar γ "heap_top" (r + 1))
        ((writeBlock (memory γ) bin (bytes.take (3 * i / 4))).set r.toNat i)

set_option hygiene false in
macro "dec_ctx" c:ident : tactic => `(tactic| (
  obtain ⟨hv, hlp, hbm0, hbm1, hl0, hl1, hb64v, hlpv, hbl, hbinv, hd1, hd2, hd3, hdec, htext, hvalid,
    htl, hroom, htop1, htop2, htop3, hht⟩ := $c
  obtain ⟨hf1, hf2, hf3, hf4⟩ := sextetCount_facts bytes.length
  have hGl : (sextetCount bytes.length : Int) ≤ b64Len := by
    have : sextetCount bytes.length ≤ b64Length variant bytes.length := by
      simp only [b64Length]; omega
    omega))

theorem decBody_ok {Q : Exit → Prop} {γ : Globals} {bin binMax b64 b64Len lenPtr variant r : Int}
    {bytes : List Int} (ctx : DecCtx γ bin binMax b64 b64Len lenPtr variant r bytes) (τ : State)
    (hI : DecInv γ bin binMax b64 b64Len lenPtr variant r bytes τ)
    (hguard : evalBExpr decGuard τ = .ok true) :
    WpD P.table Γ decBody (onOk (DecInv γ bin binMax b64 b64Len lenPtr variant r bytes) Q) τ := by
  dec_ctx ctx
  obtain ⟨⟨hb, hbm, h64, hbl, hig, hlp', hbe, hvar, hmk, hpp, hu, hret⟩, i, hi, hbrk, hbp, hal, ha0, ha1, hpend, hg⟩ := hI
  unfold decGuard at hguard
  unfold decBody
  have hmemτ : τ.glob.arrs "mem" =
      (writeBlock (memory γ) bin (bytes.take (3 * i / 4))).set r.toNat i := by
    rw [hg]; exact memory_withMemory _ _
  have hlenW : (writeBlock (memory γ) bin (bytes.take (3 * i / 4))).length = (memory γ).length := by
    apply writeBlock_length; rw [List.length_take]; simp only [memory]; omega
  have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by
    rw [hmemτ, List.length_set, hlenW]
  have hr1 : (τ.glob.arrs "mem")[r.toNat]?.getD 0 = i := by
    rw [hmemτ]; exact Lib.getD_set_self (by rw [hlenW]; simp only [memory]; omega)
  simp only [memory] at hlenτ
  wp_eval_omega [hpp, hlenτ, hbl] at hguard
  rw [hr1] at hguard
  simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
  obtain ⟨hbrk0, hib⟩ := hguard
  clear hbrk
  have hib' : (i : Int) < b64Len := by omega
  clear hib
  have hb2 : (b64 + (i : Int)).toNat < (γ.arrs "mem").length := by omega
  have hread : (τ.glob.arrs "mem")[(b64 + (i : Int)).toNat]?.getD 0 =
      (region γ b64 b64Len).getD i 0 := by
    rw [hmemτ, Lib.getD_set_ne (by omega), ← List.getD_eq_getElem?_getD, getD_writeBlock_outside]
    · rw [getD_region ⟨hb64v.1, hl0, hb64v.2.2⟩ (by omega)]; rfl
    · rw [List.length_take]; simp only [memory]; omega
    · rw [List.length_take]; unfold Disjoint at hd1; omega
  have hch : 0 < (region γ b64 b64Len).getD i 0 ∧ (region γ b64 b64Len).getD i 0 < 128 := by
    rw [htext]
    rcases Nat.lt_or_ge i (sextetCount bytes.length) with h | h
    · rw [b64Encode_getD_group _ _ h]
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sextet_range bytes i).1
      rw [hk]; exact b64Char_range' _ k (by have := (sextet_range bytes i).2; omega)
    · rw [b64Encode_getD_pad _ _ h (by omega)]; decide
  generalize hchdef : (region γ b64 b64Len).getD i 0 = ch at hread hch
  refine WpD.lassign_seq (v := ch) ?_ ?_
  · wp_eval_omega [h64, hpp, hlenτ, hr1]
    rw [hread]
    have hch0 := hch.1
    have hch1 := hch.2
    revert hch
    byte_dec ch
  refine WpD.seq_ok (decChar_ok (urlsafe variant) _ (by wp_eval [hu])) ?_
  rintro τ' rfl
  have hnorm : BV.norm 8 ch = ch := by rw [norm8]; exact Int.emod_eq_of_lt (by omega) (by omega)
  wp_eval [hnorm]
  rcases Nat.lt_or_ge i (sextetCount bytes.length) with hiG | hiG
  · -- a group: its value goes into the accumulator
    have hcv : ch = b64Char (urlsafe variant) (sextet bytes i) := by
      rw [← hchdef, htext, b64Encode_getD_group _ _ hiG]
    obtain ⟨sv, hsv⟩ := Int.eq_ofNat_of_zero_le (sextet_range bytes i).1
    have hsv1 := (sextet_range bytes i).2
    have hd : b64Value (urlsafe variant) ch = sextet bytes i := by
      rw [hcv, hsv, b64Value_b64Char _ sv (by omega)]
    rw [hd]
    refine WpD.ite_false (by wp_eval; omega) ?_
    obtain ⟨hdA, hdB⟩ := decAcc_step hvalid hiG ha0 hpend
    have hacc0 : 0 ≤ (τ.loc "acc" * 64 % 2 ^ 32 + sextet bytes i) % 2 ^ 32 :=
      Int.emod_nonneg _ (by decide)
    have hacc1 : (τ.loc "acc" * 64 % 2 ^ 32 + sextet bytes i) % 2 ^ 32 < 2 ^ 32 :=
      Int.emod_lt_of_pos _ (by decide)
    refine WpD.lassign_seq (v := (τ.loc "acc" * 64 % 2 ^ 32 + sextet bytes i) % 2 ^ 32) ?_ ?_
    · wp_eval
      try simp (disch := omega) only [Int.emod_eq_of_lt]
    refine WpD.lassign_seq (v := ((6 * i % 8 + 6 : Nat) : Int)) ?_ ?_
    · wp_eval [hal]
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    have hpos1 : (i : Int) + 1 < 2 ^ 64 := by omega
    by_cases h8 : 8 ≤ 6 * i % 8 + 6
    · -- a byte is complete
      have he : 3 * (i + 1) / 4 = 3 * i / 4 + 1 := by
        rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h | h | h | h <;> omega
      have hbi : 3 * i / 4 < bytes.length := by
        have := Nat.div_le_div_right (c := 4) (by omega : 3 * (i + 1) ≤ 3 * sextetCount bytes.length)
        omega
      refine WpD.ite_true_seq (by wp_eval; simp (disch := omega) only [Int.emod_eq_of_lt]; omega) ?_
      refine WpD.seq_assoc ?_
      refine WpD.lassign_seq (v := ((6 * i % 8 + 6 - 8 : Nat) : Int)) ?_ ?_
      · wp_eval
        simp (disch := omega) only [Int.emod_eq_of_lt]
        omega
      refine WpD.ite_false_seq (by
        wp_eval [hbm, hbp]; simp (disch := omega) only [Int.emod_eq_of_lt]; omega) ?_
      refine WpD.seq_assoc ?_
      refine WpD.store_seq (i := bin + ((3 * i / 4 : Nat) : Int)) (v := byteAt bytes (3 * i / 4))
        (by wp_eval [hb, hbp]) ?_ (by omega) (by wp_eval [hlenτ]; omega) ?_
      · wp_eval
        generalize hA : (τ.loc "acc" * 64 % 2 ^ 32 + sextet bytes i) % 2 ^ 32 = A at hacc0 hacc1 hdA
        have hA' : (τ.loc "acc" * 64 % 4294967296 + sextet bytes i) % 4294967296 = A := hA
        have hacc1' : A < 4294967296 := hacc1
        rw [hA', Int.emod_eq_of_lt hacc0 hacc1', Int.emod_eq_of_lt (a := ((6 * i % 8 + 6 - 8 : Nat) : Int))
          (by omega) (by omega), Int.toNat_natCast]
        have hq0 := Int.ediv_nonneg hacc0 (Int.le_of_lt (Lib.two_pow_pos (6 * i % 8 + 6 - 8)))
        have hq1 : A / 2 ^ (6 * i % 8 + 6 - 8) < 4294967296 :=
          Int.lt_of_le_of_lt (Int.ediv_le_self _ hacc0) hacc1
        rw [Int.emod_eq_of_lt hq0 hq1, land255 _ hq0, Int.emod_emod]
        exact hdA h8
      refine WpD.lassign_seq (v := ((3 * i / 4 + 1 : Nat) : Int)) ?_ ?_
      · wp_eval [hbp]
        try simp (disch := omega) only [Int.emod_eq_of_lt]
        omega
      refine WpD.ite_true (by wp_eval [hbrk0]) ?_
      have hr1' : ((τ.glob.arrs "mem").set (bin + ((3 * i / 4 : Nat) : Int)).toNat
          (byteAt bytes (3 * i / 4)))[r.toNat]?.getD 0 = i := by
        rw [Lib.getD_set_ne (by omega), hr1]
      refine WpD.store (i := r) (v := ((i + 1 : Nat) : Int)) (by wp_eval [hpp]) ?_ (by omega)
        (by wp_eval [hlenτ]; omega) ?_
      · wp_eval_omega [hpp, hlenτ, hr1']
        first | rw [hr1'] | rw [hr1]
        try simp (disch := omega) only [Int.emod_eq_of_lt]
        omega
      simp only [onOk_ok, DecInv]
      wp_eval
      refine ⟨by unfold DecFix; wp_eval; exact ⟨hb, hbm, h64, hbl, hig, hlp', hbe, hvar, hmk, hpp, hu, hret⟩,
        i + 1, by omega, Or.inl hbrk0, by rw [he], by congr 1; omega, hacc0, hacc1, hdB, ?_⟩
      rw [hmemτ, hg, he, take_succ_getD (by omega)]
      have e1 : (bin + ((3 * i / 4 : Nat) : Int)).toNat = bin.toNat + (bytes.take (3 * i / 4)).length := by
        rw [List.length_take]; omega
      rw [e1, Lib.set_comm (i := r.toNat) (by rw [List.length_take]; omega), Lib.set_set_same,
        writeBlock_snoc (by rw [List.length_take]; simp only [memory]; omega)]
      simp only [withMemory, Globals.putArr, Lib.upd_upd_same, byteAt]
    · -- no byte yet
      have he : 3 * (i + 1) / 4 = 3 * i / 4 := by omega
      refine WpD.ite_false_seq (by
        wp_eval; simp (disch := omega) only [Int.emod_eq_of_lt]; omega) (WpD.skip_seq ?_)
      refine WpD.ite_true (by wp_eval [hbrk0]) ?_
      refine WpD.store (i := r) (v := ((i + 1 : Nat) : Int)) (by wp_eval [hpp]) ?_ (by omega)
        (by wp_eval [hlenτ]; omega) ?_
      · wp_eval_omega [hpp, hlenτ, hr1]
        try simp (disch := omega) only [Int.emod_eq_of_lt]
        omega
      simp only [onOk_ok, DecInv]
      wp_eval
      refine ⟨by unfold DecFix; wp_eval; exact ⟨hb, hbm, h64, hbl, hig, hlp', hbe, hvar, hmk, hpp, hu, hret⟩,
        i + 1, by omega, Or.inl hbrk0, by rw [he, hbp], by congr 1; omega, hacc0, hacc1, hdB, ?_⟩
      rw [hmemτ, hg, he, Lib.set_set_same]
      simp only [withMemory, Globals.putArr, Lib.upd_upd_same]
  · -- the first `=`: the loop stops
    have hiG' : i = sextetCount bytes.length := by omega
    subst hiG'
    have hcv : ch = 61 := by
      rw [← hchdef, htext, b64Encode_getD_pad _ _ (Nat.le_refl _) (by omega)]
    rw [hcv, b64Value_pad]
    refine WpD.ite_true (by wp_eval) ?_
    refine WpD.lassign_seq (v := 0) rfl ?_
    refine WpD.ite_false_seq (by wp_eval [hig]) (WpD.skip_seq ?_)
    refine WpD.ite_false (by wp_eval [hig]) ?_
    refine WpD.lassign (v := 1) rfl ?_
    simp only [onOk_ok, DecInv]
    wp_eval
    refine ⟨by unfold DecFix; wp_eval; exact ⟨hb, hbm, h64, hbl, hig, hlp', hbe, hvar, hmk, hpp, hu, hret⟩,
      _, hi, rfl, hbp, hal, ha0, ha1, hpend, hg⟩

/-- The decoder's final globals. -/
def decFinal (γ : Globals) (bin b64Len lenPtr r : Int) (bytes : List Int) : Globals :=
  withMemory γ (((writeBlock (memory γ) bin bytes).set lenPtr.toNat bytes.length).set r.toNat b64Len)

theorem decExit_ok {γ : Globals} {bin binMax b64 b64Len lenPtr variant r : Int}
    {bytes : List Int} (ctx : DecCtx γ bin binMax b64 b64Len lenPtr variant r bytes) (τ : State)
    (hI : DecInv γ bin binMax b64 b64Len lenPtr variant r bytes τ)
    (hguard : evalBExpr decGuard τ = .ok false) :
    WpD P.table Γ decEpi (fun e => ∃ σ', e = .ret (some 0) σ' ∧
      σ'.glob = decFinal γ bin b64Len lenPtr r bytes) τ := by
  dec_ctx ctx
  obtain ⟨⟨hb, hbm, h64, hbl, hig, hlp', hbe, hvar, hmk, hpp, hu, hret⟩, i, hi, hbrk, hbp, hal, ha0, ha1, hpend, hg⟩ := hI
  unfold decGuard at hguard
  unfold decEpi
  have hmemτ : τ.glob.arrs "mem" =
      (writeBlock (memory γ) bin (bytes.take (3 * i / 4))).set r.toNat i := by
    rw [hg]; exact memory_withMemory _ _
  have hlenW : (writeBlock (memory γ) bin (bytes.take (3 * i / 4))).length = (memory γ).length := by
    apply writeBlock_length; rw [List.length_take]; simp only [memory]; omega
  have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by
    rw [hmemτ, List.length_set, hlenW]
  have hr1 : (τ.glob.arrs "mem")[r.toNat]?.getD 0 = i := by
    rw [hmemτ]; exact Lib.getD_set_self (by rw [hlenW]; simp only [memory]; omega)
  simp only [memory] at hlenτ
  have hiG : i = sextetCount bytes.length := by
    rcases hbrk with h | ⟨_, h⟩
    · wp_eval_omega [h, hpp, hlenτ, hbl] at hguard
      rw [hr1] at hguard
      simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
      omega
    · exact h
  subst hiG
  clear hbrk
  rw [hf1, List.take_length] at hmemτ hg
  rw [hf1] at hbp hpend
  have hz : byteAt bytes bytes.length = 0 := by simp [byteAt]
  rw [hz, Int.zero_ediv] at hpend
  refine WpD.seq (fun τ' => DecFix bin binMax b64 b64Len lenPtr variant r (urlsafe variant) τ' ∧
    τ'.loc "bin_pos" = bytes.length ∧ τ'.glob = withMemory (Globals.setVar γ "heap_top" (r + 1))
      ((writeBlock (memory γ) bin bytes).set r.toNat b64Len)) ?_ ?_
  · refine WpD.ite_false ?_ ?_
    · wp_eval [hal]
      simp only [Int.one_mul]
      rw [mask_eval _ _ hf2, hpend]
      refine ⟨?_, rfl⟩
      have := hf2
      generalize 6 * sextetCount bytes.length % 8 = L at this ⊢
      omega
    have hpadl : padLength variant bytes.length =
        if padded variant then 6 * sextetCount bytes.length % 8 / 2 else 0 := by
      simp only [padLength, sextetCount] at hf3 ⊢; rw [hf3]
    have hbl2 : b64Len = sextetCount bytes.length + padLength variant bytes.length := by
      have key : ∀ (a b : Nat) (c : Int), 0 ≤ c → a + b = c.toNat → c = a + b := by
        intros; omega
      exact key _ _ _ hl0 htl
    have hfix : DecFix bin binMax b64 b64Len lenPtr variant r (urlsafe variant) τ :=
      ⟨hb, hbm, h64, hbl, hig, hlp', hbe, hvar, hmk, hpp, hu, hret⟩
    have hgv : evalBExpr (V "ret" ==? 0 &&? BV.eq 32 (BV.band 32 (V "variant") 2) 0) τ =
        .ok (padded variant) := by
      simp only [ValidVariant, VARIANT_ORIGINAL, VARIANT_ORIGINAL_NO_PADDING, VARIANT_URLSAFE,
        VARIANT_URLSAFE_NO_PADDING] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> wp_eval [hret, hvar] <;> decide
    refine WpD.ite hgv ?_
    cases hpd : padded variant
    · simp only [hpd, Bool.false_eq_true, ite_false] at hpadl
      simp only [Bool.false_eq_true, ite_false]
      refine WpD.skip ?_
      refine ⟨hfix, hbp, ?_⟩
      rw [hg, show b64Len = (sextetCount bytes.length : Int) by rw [hbl2, hpadl]; rfl]
    · simp only [hpd, ite_true] at hpadl
      simp only [ite_true]
      rw [hpadl] at hbl2
      have hcell : cell τ.glob r = (sextetCount bytes.length : Int) := by
        simp only [cell, memory]; rw [List.getD_eq_getElem?_getD, hr1]
      have hp2 : (((6 * sextetCount bytes.length % 8 : Nat) : Int) % 18446744073709551616 / 2) =
          ((6 * sextetCount bytes.length % 8 / 2 : Nat) : Int) := by omega
      have hpads : ∀ off : Int, 0 ≤ off → off < ((6 * sextetCount bytes.length % 8 / 2 : Nat) : Int) →
          cell τ.glob (b64 + (sextetCount bytes.length : Int) + off) = 61 := by
        intro off h0 h1
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        simp only [cell, memory]
        rw [hmemτ, List.getD_eq_getElem?_getD, Lib.getD_set_ne (by omega),
          ← List.getD_eq_getElem?_getD, getD_writeBlock_outside (by simp only [memory]; omega)
            (by unfold Disjoint at hd1; omega)]
        have := getD_region (state := γ) (base := b64) (length := b64Len)
          (offset := sextetCount bytes.length + k) ⟨hb64v.1, hl0, hb64v.2.2⟩ (by omega)
        simp only [cell, memory] at this
        change (γ.arrs "mem").getD _ 0 = 61
        rw [show b64 + ↑(sextetCount bytes.length) + ↑k = b64 + ((sextetCount bytes.length + k : Nat) : Int)
          by push_cast; omega, ← this, htext]
        exact b64Encode_getD_pad _ _ (by omega) (by omega)
      wp_call
      case pre =>
        rw [h64, hbl, hpp, hig, hal, hp2]
        simp only [SkipPadding.spec, RegionValid, Disjoint, FitsSize, hcell]
        simp only [memory] at hlenτ ⊢
        refine ⟨trivial, ⟨hl0, hl1⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega,
          ⟨by omega, by omega, by omega⟩, by omega, hpads⟩
      case post =>
        rintro v γ' ⟨rfl, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · unfold DecFix; wp_eval
          exact ⟨hb, hbm, h64, hbl, hig, hlp', hbe, hvar, hmk, hpp, hu⟩
        · wp_eval; exact hbp
        · rw [hpp, hal, hp2]
          simp only [setCell, hcell]
          rw [hg, memory_withMemory, withMemory_withMemory, Lib.set_set_same]
          congr 2
          omega
  rintro τ' ⟨⟨hb', hbm', h64', hbl', hig', hlp'', hbe', hvar', hmk', hpp', hu', hret'⟩, hbp', hg'⟩
  have hmem' : τ'.glob.arrs "mem" = (writeBlock (memory γ) bin bytes).set r.toNat b64Len := by
    rw [hg']; exact memory_withMemory _ _
  have hlenW' : (writeBlock (memory γ) bin bytes).length = (memory γ).length := by
    apply writeBlock_length; simp only [memory]; omega
  have hlen' : (τ'.glob.arrs "mem").length = (γ.arrs "mem").length := by
    rw [hmem', List.length_set, hlenW']; rfl
  have hr2 : (τ'.glob.arrs "mem")[r.toNat]?.getD 0 = b64Len := by
    rw [hmem']; exact Lib.getD_set_self (by rw [hlenW']; simp only [memory]; omega)
  refine WpD.ite_false_seq (by wp_eval [hret']) ?_
  refine WpD.ite_false_seq (by wp_eval [hig']) (WpD.skip_seq ?_)
  refine WpD.ite_false_seq (by wp_eval [hbe']) ?_
  refine WpD.ite_false_seq (by wp_eval_omega [hpp', hbl', hlen', hr2]) (WpD.skip_seq ?_)
  refine WpD.ite_true_seq (by wp_eval [hlp'']; omega) ?_
  refine WpD.store_seq (i := lenPtr) (v := bytes.length) (by wp_eval [hlp'']) (by wp_eval [hbp'])
    (by omega) (by wp_eval [hlen']; omega) ?_
  refine WpD.gassign_seq (v := r) (by wp_eval [hmk']) ?_
  refine WpD.retv (v := 0) (by wp_eval [hret']) ?_
  refine ⟨_, rfl, ?_⟩
  wp_eval
  rw [hmem', hg']
  simp only [decFinal, withMemory, Globals.putArr, Globals.setVar, Lib.upd_upd_same]
  rw [Lib.set_comm (by omega)]
  congr 1
  rw [← hht]; exact Lib.upd_eta

theorem base642bin_ok : ProcWp Γ Base642bin.contract P.table "sodium_base642bin" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [bin, binMax, b64, b64Len, ignore, lenPtr, b64End, variant],
    ⟨hv, hig, hbe, hlp, ⟨hbm0, hbm1⟩, ⟨hl0, hl1⟩, hroom, hb64v, hlpv, htop1, htop2,
      bytes, hdec, hbl, hbinv, htop3, hdis⟩ =>
  simp only at hig hbe hroom hb64v hlpv htop1 htop2 hdec hbinv htop3 hdis
  subst hig hbe
  simp only [RegionValid, ArenaRoom, memory] at hb64v hlpv hbinv hroom
  simp only [Int.ofNat_eq_natCast] at hroom
  simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    forall_eq, or_false, and_true, imp_false, List.forall_mem_cons] at hdis
  obtain ⟨⟨hd1, hd2⟩, hd3, -⟩ := hdis
  clear hlen hpre
  obtain ⟨htext, hvalid⟩ := b64Decode_spec hdec
  have htl := region_length (state := γ) (base := b64) (length := b64Len) ⟨hb64v.1, hl0, hb64v.2.2⟩
  rw [htext, b64Encode_length] at htl
  simp only [sodium_base642bin, sodium_base642binBody, Base642bin.contract, ReturnSpec.toContract,
    Base642bin.spec]
  generalize hht : γ.vars "heap_top" = ht at hroom htop1 htop2 htop3
  wp_step
  wp_call
  case pre => trivial
  case post =>
  rintro r γ' hpost
  simp only [ArenaAlloc.spec] at hpost
  wp_eval [hht] at hpost
  rw [if_neg (by omega)] at hpost
  obtain ⟨rfl, rfl⟩ := hpost
  refine WpD.ite_false_seq (by wp_eval; omega) (WpD.skip_seq ?_)
  refine WpD.lassign_seq (v := 0) rfl ?_
  refine WpD.store_seq (i := r) (v := 0) (by wp_eval) rfl (by omega) (by
    wp_eval [Globals.setVar]; omega) ?_
  refine WpD.lassign_seq (v := 0) rfl ?_
  refine WpD.lassign_seq (v := 0) rfl ?_
  refine WpD.lassign_seq (v := 0) rfl ?_
  wp_call
  case pre => exact hv
  case post =>
  rintro γ'' hγ
  subst γ''
  refine WpD.lassign_seq (v := if urlsafe variant then 4 else 0) ?_ ?_
  · wp_eval
    simp only [ValidVariant, VARIANT_ORIGINAL, VARIANT_ORIGINAL_NO_PADDING, VARIANT_URLSAFE,
      VARIANT_URLSAFE_NO_PADDING] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  refine WpD.lassign_seq (v := 0) rfl ?_
  have ctx : DecCtx γ bin binMax b64 b64Len lenPtr variant r bytes :=
    ⟨hv, hlp, hbm0, hbm1, hl0, hl1, hb64v, ⟨hlpv.1, by decide, hlpv.2.2⟩, hbl, hbinv, hd1, hd2, hd3, hdec, htext, hvalid,
      htl, hroom, htop1, htop2, htop3, hht⟩
  refine WpD.while_seq (c := decBody) (c₂ := decEpi)
    (DecInv γ bin binMax b64 b64Len lenPtr variant r bytes) ?_ ?_
    (fun τ hI hg => decBody_ok ctx τ hI hg) (fun τ hI hg => (decExit_ok ctx τ hI hg).conseq ?_)
  · refine ⟨by unfold DecFix; wp_eval; exact hht, 0, by omega, Or.inl (by wp_eval),
      by wp_eval; simp, by wp_eval; simp, by wp_eval, by wp_eval, ?_, ?_⟩
    · have := byteAt_range hvalid 0
      wp_eval
      simp only [Nat.zero_mod, Nat.zero_div, Nat.sub_zero, Int.pow_zero, Int.reducePow]
      omega
    · rw [Nat.zero_div, List.take_zero, writeBlock_nil _ _ (by simp only [memory]; omega)]
      wp_eval
      simp [withMemory, Globals.putArr, Globals.setVar, memory]
  · rintro τ ⟨⟨hb, hbm, h64, hbl, hig, hlp', hbe, hvar, hmk, hpp, hu, hret⟩, i, hi, hbrk, hbp, hal, ha0, ha1, hpend, hg⟩
    have hmemτ : τ.glob.arrs "mem" =
        (writeBlock (memory γ) bin (bytes.take (3 * i / 4))).set r.toNat i := by
      rw [hg]; exact memory_withMemory _ _
    have hlenW : (writeBlock (memory γ) bin (bytes.take (3 * i / 4))).length = (memory γ).length := by
      apply writeBlock_length; rw [List.length_take]; simp only [memory]; omega
    have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by
      rw [hmemτ, List.length_set, hlenW]
    simp only [memory] at hlenτ
    wp_eval_omega [hpp, hlenτ]
  · rintro e ⟨σ', rfl, hσ'⟩
    refine ⟨bytes, hdec, rfl, ?_⟩
    rw [hσ', decFinal, hht]

end SodiumRef

theorem sodium_sodium_base642bin_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.Base642bin.contract Sodium.Specs.library.table "sodium_base642bin" :=
  SodiumRef.base642bin_ok
