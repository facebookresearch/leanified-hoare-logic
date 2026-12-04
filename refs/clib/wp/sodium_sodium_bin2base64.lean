/-! Reference proof for `sodium_sodium_bin2base64` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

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

theorem withMemory_self (state : Globals) : withMemory state (memory state) = state := by
  simp only [withMemory, Globals.putArr, memory, Lib.upd_eta]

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

/-- Reading byte `i` into the accumulator: the low `p + 8` bits are the
    pending bits of byte `i - 1` then byte `i`. -/
theorem encAcc_window {bytes : List Int} {i : Nat} {acc : Int} (valid : ByteString bytes)
    (accNonneg : 0 ≤ acc)
    (pending : acc % 2 ^ (8 * i % 6) = byteAt bytes (i - 1) % 2 ^ (8 * i % 6)) :
    (acc * 256 + byteAt bytes i) % 2 ^ 32 % 2 ^ (8 * i % 6 + 8) =
      byteAt bytes (i - 1) % 2 ^ (8 * i % 6) * 256 + byteAt bytes i := by
  obtain ⟨b0, b1⟩ := byteAt_range valid i
  obtain ⟨a0, a1⟩ := byteAt_range valid (i - 1)
  have hk : 8 * i % 6 = 0 ∨ 8 * i % 6 = 2 ∨ 8 * i % 6 = 4 := by omega
  rcases hk with hk | hk | hk <;> rw [hk] at pending ⊢ <;>
    simp only [Nat.zero_add, Nat.reduceAdd, Int.reducePow] at pending ⊢ <;> omega

/-- The `m`-th group the inner loop emits in the pass of byte `i`. -/
theorem encArg_sextet {bytes : List Int} {i m : Nat} {acc : Int} (valid : ByteString bytes)
    (groups : m < (8 * i % 6 + 8) / 6)
    (window : acc % 2 ^ (8 * i % 6 + 8) =
      byteAt bytes (i - 1) % 2 ^ (8 * i % 6) * 256 + byteAt bytes i) :
    acc / 2 ^ (8 * i % 6 + 8 - 6 * (m + 1)) % 64 = sextet bytes (4 * i / 3 + m) := by
  obtain ⟨a0, a1⟩ := byteAt_range valid (i - 1)
  obtain ⟨b0, b1⟩ := byteAt_range valid i
  obtain ⟨c0, c1⟩ := byteAt_range valid (i + 1)
  unfold sextet
  have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hc with hc | hc | hc
  · have hr : 8 * i % 6 = 0 := by omega
    have hm : m = 0 := by omega
    subst hm
    rw [hr] at window
    have e1 : 6 * (4 * i / 3 + 0) / 8 = i := by omega
    have e2 : 6 * (4 * i / 3 + 0) % 8 = 0 := by omega
    have e3 : (8 * i % 6 + 8 - 6 * (0 + 1) : Nat) = 2 := by omega
    rw [e1, e2, e3]
    simp only [Nat.zero_add, Nat.sub_zero, Int.reducePow, Int.pow_zero] at window ⊢
    omega
  · have hr : 8 * i % 6 = 2 := by omega
    have hm : m = 0 := by omega
    subst hm
    rw [hr] at window
    have e1 : 6 * (4 * i / 3 + 0) / 8 = i - 1 := by omega
    have e2 : 6 * (4 * i / 3 + 0) % 8 = 6 := by omega
    have e3 : (8 * i % 6 + 8 - 6 * (0 + 1) : Nat) = 4 := by omega
    have e4 : i - 1 + 1 = i := by omega
    rw [e1, e2, e3]; dsimp only; rw [e4]
    simp only [Nat.reduceAdd, Nat.reduceSub, Int.reducePow] at window ⊢
    omega
  · have hr : 8 * i % 6 = 4 := by omega
    rw [hr] at window
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with hm | hm <;> subst hm
    · have e1 : 6 * (4 * i / 3 + 0) / 8 = i - 1 := by omega
      have e2 : 6 * (4 * i / 3 + 0) % 8 = 4 := by omega
      have e3 : (8 * i % 6 + 8 - 6 * (0 + 1) : Nat) = 6 := by omega
      have e4 : i - 1 + 1 = i := by omega
      rw [e1, e2, e3]; dsimp only; rw [e4]
      simp only [Nat.reduceAdd, Nat.reduceSub, Int.reducePow] at window ⊢
      omega
    · have e1 : 6 * (4 * i / 3 + 1) / 8 = i := by omega
      have e2 : 6 * (4 * i / 3 + 1) % 8 = 2 := by omega
      have e3 : (8 * i % 6 + 8 - 6 * (1 + 1) : Nat) = 0 := by omega
      rw [e1, e2, e3]
      simp only [Nat.reduceAdd, Nat.reduceSub, Int.reducePow, Int.pow_zero] at window ⊢
      omega

/-- After the inner loop, the bits left are the low `8(i+1) mod 6` bits of byte `i`. -/
theorem encPending_next {bytes : List Int} {i : Nat} {acc : Int}
    (window : acc % 2 ^ (8 * i % 6 + 8) =
      byteAt bytes (i - 1) % 2 ^ (8 * i % 6) * 256 + byteAt bytes i) :
    acc % 2 ^ (8 * (i + 1) % 6) = byteAt bytes (i + 1 - 1) % 2 ^ (8 * (i + 1) % 6) := by
  simp only [Nat.add_sub_cancel]
  have cases : 8 * i % 6 = 0 ∧ 8 * (i + 1) % 6 = 2 ∨ 8 * i % 6 = 2 ∧ 8 * (i + 1) % 6 = 4 ∨
      8 * i % 6 = 4 ∧ 8 * (i + 1) % 6 = 0 := by omega
  rcases cases with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at window <;> rw [h']
  · rw [← Int.emod_emod_of_dvd acc (show (2 : Int) ^ 2 ∣ 2 ^ (0 + 8) by decide), window]
    omega
  · rw [← Int.emod_emod_of_dvd acc (show (2 : Int) ^ 4 ∣ 2 ^ (2 + 8) by decide), window]
    omega
  · simp

/-- The last, partial group: the input's last group, completed with zero bits. -/
theorem encTail_sextet {bytes : List Int} {acc : Int} (valid : ByteString bytes)
    (partialGroup : 8 * bytes.length % 6 ≠ 0)
    (pending : acc % 2 ^ (8 * bytes.length % 6) =
      byteAt bytes (bytes.length - 1) % 2 ^ (8 * bytes.length % 6)) :
    acc * 2 ^ (6 - 8 * bytes.length % 6) % 2 ^ 32 % 64 = sextet bytes (4 * bytes.length / 3) := by
  have past : byteAt bytes bytes.length = 0 := by simp [byteAt]
  obtain ⟨a0, a1⟩ := byteAt_range valid (bytes.length - 1)
  obtain ⟨m, hm | hm⟩ : ∃ m, bytes.length = 3 * m + 1 ∨ bytes.length = 3 * m + 2 := by
    refine ⟨bytes.length / 3, ?_⟩; omega
  · have hp : 8 * bytes.length % 6 = 2 := by omega
    have hk : 4 * bytes.length / 3 = 4 * m + 1 := by omega
    have hb : 6 * (4 * m + 1) / 8 = bytes.length - 1 := by omega
    have ho : 6 * (4 * m + 1) % 8 = 6 := by omega
    have hn : bytes.length - 1 + 1 = bytes.length := by omega
    rw [hp] at pending ⊢
    rw [hk]
    unfold sextet
    simp only [hb, ho, hn, past]
    simp only [Nat.reduceSub, Int.reducePow] at pending ⊢
    omega
  · have hp : 8 * bytes.length % 6 = 4 := by omega
    have hk : 4 * bytes.length / 3 = 4 * m + 2 := by omega
    have hb : 6 * (4 * m + 2) / 8 = bytes.length - 1 := by omega
    have ho : 6 * (4 * m + 2) % 8 = 4 := by omega
    have hn : bytes.length - 1 + 1 = bytes.length := by omega
    rw [hp] at pending ⊢
    rw [hk]
    unfold sextet
    simp only [hb, ho, hn, past]
    simp only [Nat.reduceSub, Int.reducePow] at pending ⊢
    omega

theorem land63 (a : Int) (h : 0 ≤ a) : ((a.toNat &&& 63 : Nat) : Int) = a % 64 := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem b64Char_range (url : Bool) : ∀ v : Nat, v < 64 →
    0 ≤ b64Char url v ∧ b64Char url v < 256 := by
  cases url <;> decide

theorem sextets_length (x : List Int) : (sextets x).length = sextetCount x.length := by
  simp [sextets]

theorem sextets_getD {x : List Int} {c : Nat} (h : c < sextetCount x.length) :
    (sextets x).getD c 0 = sextet x c := by
  simp [sextets, List.getD_eq_getElem?_getD, h]

theorem sextet_range (x : List Int) (c : Nat) : 0 ≤ sextet x c ∧ sextet x c < 64 := by
  unfold sextet
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

/-- The characters of the first `count` groups. -/
def chars (url : Bool) (bytes : List Int) (count : Nat) : List Int :=
  ((sextets bytes).take count).map (b64Char url)

theorem chars_length {url : Bool} {x : List Int} {c : Nat} (h : c ≤ sextetCount x.length) :
    (chars url x c).length = c := by
  simp [chars, sextets_length]; omega

theorem chars_succ {url : Bool} {x : List Int} {c : Nat} (h : c < sextetCount x.length) :
    chars url x (c + 1) = chars url x c ++ [b64Char url (sextet x c)] := by
  unfold chars
  rw [take_succ_getD (by rw [sextets_length]; exact h), sextets_getD h]
  simp

/-- The character maps, by alphabet. -/
def mapName (url : Bool) : PName :=
  if url then "b64_byte_to_urlsafe_char" else "b64_byte_to_char"

def mapProc (url : Bool) : Proc :=
  if url then b64_byte_to_urlsafe_char else b64_byte_to_char

def mapSpec (url : Bool) : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [value] => 0 ≤ value ∧ value < 64
    | _ => False
  post := fun args state result final =>
    match args with
    | [value] => result = b64Char url value ∧ final = state
    | _ => False

theorem mapName_spec (url : Bool) :
    specOf Specs.contractTable (mapName url) = some (ReturnSpec.toContract (mapSpec url)) := by
  cases url <;> rfl

theorem mapName_proc (url : Bool) : P.table (mapName url) = some (mapProc url) := by
  cases url <;> rfl

theorem mapProc_params (url : Bool) : (mapProc url).params.length = 1 := by
  cases url <;> rfl

def drainBody (url : Bool) : Cmd :=
  "acc_len" ::= BV.sub 64 (V "acc_len") 6 ;;
  "ch" ::= CALL (mapName url) [BV.band 32 (BV.lshr 32 (V "acc") (V "acc_len")) 63] ;;
  "mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.cast 8 (V "ch") ;;
  "b64_pos" ::= BV.add 64 (V "b64_pos") 1

def drainLoop (url : Bool) : Cmd := WHILE (BV.ule 64 6 (V "acc_len")) (drainBody url)

def outerBody (url : Bool) : Cmd :=
  "acc" ::= BV.add 32 (BV.shl 32 (V "acc") 8) (BV.cast 8 (A "mem" (V "bin" + V "bin_pos"))) ;;
  "bin_pos" ::= BV.add 64 (V "bin_pos") 1 ;;
  "acc_len" ::= BV.add 64 (V "acc_len") 8 ;;
  drainLoop url

def outerLoop (url : Bool) : Cmd := WHILE (BV.ult 64 (V "bin_pos") (V "bin_len")) (outerBody url)

def tailCmd (url : Bool) : Cmd :=
  WHEN (BV.ult 64 0 (V "acc_len")) (
    "ch" ::= CALL (mapName url) [BV.band 32 (BV.shl 32 (V "acc") (BV.sub 64 6 (V "acc_len"))) 63] ;;
    "mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.cast 8 (V "ch") ;;
    "b64_pos" ::= BV.add 64 (V "b64_pos") 1)

/-- The context of the encoding loops. -/
structure EncCtx (γ : Globals) (bin n b64 ML : Int) : Prop where
  valid : ByteString (region γ bin n)
  n0 : 0 ≤ n
  n1 : n < 2 ^ 64
  xlen : (region γ bin n).length = n.toNat
  bin0 : 0 ≤ bin
  binfit : bin.toNat + n.toNat ≤ (memory γ).length
  b640 : 0 ≤ b64
  b64fit : b64.toNat + ML.toNat ≤ (memory γ).length
  ml : (sextetCount n.toNat : Int) < ML
  ml1 : ML < 2 ^ 64
  dis : bin + n ≤ b64 ∨ b64 + ML ≤ bin

/-- The locals the loops do not write. -/
def EncFix (bin n b64 BL ML variant : Int) (τ : State) : Prop :=
  τ.loc "bin" = bin ∧ τ.loc "bin_len" = n ∧ τ.loc "b64" = b64 ∧ τ.loc "b64_len" = BL ∧
    τ.loc "b64_maxlen" = ML ∧ τ.loc "variant" = variant

theorem drain_ok (url : Bool) {γ : Globals} {bin n b64 ML BL variant : Int} (ctx : EncCtx γ bin n b64 ML)
    (i : Nat) (hi : (i : Int) < n) (σ : State) (hfix : EncFix bin n b64 BL ML variant σ)
    (hbp : σ.loc "bin_pos" = (i + 1 : Nat)) (hpos : σ.loc "b64_pos" = (4 * i / 3 : Nat))
    (hlen : σ.loc "acc_len" = (8 * i % 6 + 8 : Nat))
    (ha0 : 0 ≤ σ.loc "acc") (ha1 : σ.loc "acc" < 2 ^ 32)
    (hwin : σ.loc "acc" % 2 ^ (8 * i % 6 + 8) =
      byteAt (region γ bin n) (i - 1) % 2 ^ (8 * i % 6) * 256 + byteAt (region γ bin n) i)
    (hg : σ.glob = withMemory γ (writeBlock (memory γ) b64 (chars url (region γ bin n) (4 * i / 3)))) :
    WpD P.table Γ (drainLoop url) (okOnly fun τ => EncFix bin n b64 BL ML variant τ ∧
      τ.loc "bin_pos" = (i + 1 : Nat) ∧ τ.loc "b64_pos" = (4 * (i + 1) / 3 : Nat) ∧
      τ.loc "acc_len" = (8 * (i + 1) % 6 : Nat) ∧ 0 ≤ τ.loc "acc" ∧ τ.loc "acc" < 2 ^ 32 ∧
      τ.loc "acc" % 2 ^ (8 * (i + 1) % 6) =
        byteAt (region γ bin n) (i + 1 - 1) % 2 ^ (8 * (i + 1) % 6) ∧
      τ.glob = withMemory γ (writeBlock (memory γ) b64
        (chars url (region γ bin n) (4 * (i + 1) / 3)))) σ := by
  unfold drainLoop
  wp_while (fun τ => EncFix bin n b64 BL ML variant τ ∧ τ.loc "bin_pos" = (i + 1 : Nat) ∧
    ∃ m : Nat, m ≤ (8 * i % 6 + 8) / 6 ∧ τ.loc "b64_pos" = (4 * i / 3 + m : Nat) ∧
      τ.loc "acc_len" = (8 * i % 6 + 8 - 6 * m : Nat) ∧
      τ.loc "acc" = σ.loc "acc" ∧
      τ.glob = withMemory γ (writeBlock (memory γ) b64 (chars url (region γ bin n) (4 * i / 3 + m))))
  case init => exact ⟨hfix, hbp, 0, by omega, by simpa using hpos, by simpa using hlen, rfl, by simpa using hg⟩
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨hfix', hbp', m, hm, hpos', hlen', hacc, hg'⟩ hguard
    wp_eval [hlen'] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    obtain ⟨hb, hn, h64, hBL, hML, hvar⟩ := hfix'
    have hm' : m < (8 * i % 6 + 8) / 6 := by omega
    have hc : 4 * i / 3 + m < sextetCount (region γ bin n).length := by
      rw [ctx.xlen, sextetCount]; omega
    have hsx := encArg_sextet ctx.valid hm' hwin
    have hsr := sextet_range (region γ bin n) (4 * i / 3 + m)
    have hcl := chars_length (url := url) (Nat.le_of_lt hc)
    have hmemτ : τ.glob.arrs "mem" =
        writeBlock (memory γ) b64 (chars url (region γ bin n) (4 * i / 3 + m)) := by
      rw [hg']; exact memory_withMemory _ _
    have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by
      rw [hmemτ, writeBlock_length]; have := ctx.ml; have := ctx.b64fit; rw [ctx.xlen] at hc; omega
    unfold drainBody
    refine WpD.lassign_seq (v := ((8 * i % 6 + 8 - 6 * (m + 1) : Nat) : Int)) ?_ ?_
    · wp_eval [hlen']
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    refine WpD.seq_wp (WpD.lcall_returning (mapName_spec url)
      (vs := [sextet (region γ bin n) (4 * i / 3 + m)]) ?_ (mapName_proc url)
      (by simp [mapProc_params]) ?_ ?_)
    · wp_eval [hacc]
      simp (disch := omega) only [Int.emod_eq_of_lt]
      simp only [Int.toNat_natCast]
      have hd0 := Int.ediv_nonneg ha0 (Int.le_of_lt (Lib.two_pow_pos (8 * i % 6 + 8 - 6 * (m + 1))))
      have hd1 : σ.loc "acc" / 2 ^ (8 * i % 6 + 8 - 6 * (m + 1)) < 4294967296 :=
        Int.lt_of_le_of_lt (Int.ediv_le_self (2 ^ (8 * i % 6 + 8 - 6 * (m + 1))) ha0) ha1
      rw [Int.emod_eq_of_lt hd0 hd1, land63 _ hd0, hsx]
    · exact hsr
    rintro v γ' ⟨rfl, rfl⟩
    simp only [onOk_ok]
    have hcr : 0 ≤ b64Char url (sextet (region γ bin n) (4 * i / 3 + m)) ∧
        b64Char url (sextet (region γ bin n) (4 * i / 3 + m)) < 256 := by
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hsr.1
      rw [hk]; exact b64Char_range url k (by omega)
    have := ctx.ml; have := ctx.b64fit; have := ctx.ml1
    rw [ctx.xlen] at hc
    refine WpD.store_seq (i := b64 + ((4 * i / 3 + m : Nat) : Int))
      (v := b64Char url (sextet (region γ bin n) (4 * i / 3 + m))) ?_ ?_ (by have := ctx.b640; omega) ?_ ?_
    · wp_eval [h64, hpos']
    · wp_eval
      exact Int.emod_eq_of_lt hcr.1 hcr.2
    · wp_eval [hlenτ]; omega
    refine WpD.lassign (v := ((4 * i / 3 + (m + 1) : Nat) : Int)) ?_ ?_
    · wp_eval [hpos']
      try simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    wp_eval
    refine ⟨⟨hb, hn, h64, hBL, hML, hvar⟩, hbp', m + 1, hm', rfl, rfl, hacc, ?_⟩
    · rw [hmemτ, hg', ← Nat.add_assoc, chars_succ (by rw [ctx.xlen]; exact hc)]
      have e1 : (b64 + ((4 * i / 3 + m : Nat) : Int)).toNat =
          b64.toNat + (chars url (region γ bin n) (4 * i / 3 + m)).length := by
        rw [hcl]; have := ctx.b640; omega
      rw [e1, writeBlock_snoc (by rw [hcl]; omega)]
      simp only [withMemory, Globals.putArr, Lib.upd_upd_same]
  case exit =>
    rintro τ ⟨hfix', hbp', m, hm, hpos', hlen', hacc, hg'⟩ hguard
    wp_eval [hlen'] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hm2 : m = (8 * i % 6 + 8) / 6 := by omega
    subst hm2
    have e : 4 * i / 3 + (8 * i % 6 + 8) / 6 = 4 * (i + 1) / 3 := by
      rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h <;> omega
    refine ⟨hfix', hbp', by rw [hpos', e], by rw [hlen']; congr 1; omega, by rw [hacc]; exact ha0,
      by rw [hacc]; exact ha1, ?_, by rw [hg', e]⟩
    rw [hacc]; exact encPending_next hwin

theorem chars_all (url : Bool) (x : List Int) :
    chars url x (sextetCount x.length) = (sextets x).map (b64Char url) := by
  unfold chars; rw [List.take_of_length_le (by rw [sextets_length]; exact Nat.le_refl _)]

theorem enc_ok (url : Bool) {γ : Globals} {bin n b64 ML BL variant : Int}
    (ctx : EncCtx γ bin n b64 ML) (σ : State) (hfix : EncFix bin n b64 BL ML variant σ)
    (hbp : σ.loc "bin_pos" = 0) (hpos : σ.loc "b64_pos" = 0) (hlen : σ.loc "acc_len" = 0)
    (hacc : σ.loc "acc" = 0) (hg : σ.glob = γ) :
    WpD P.table Γ (outerLoop url ;; tailCmd url) (okOnly fun τ => EncFix bin n b64 BL ML variant τ ∧
      τ.loc "b64_pos" = (sextetCount n.toNat : Nat) ∧
      τ.glob = withMemory γ (writeBlock (memory γ) b64
        ((sextets (region γ bin n)).map (b64Char url)))) σ := by
  have hlenmem : ∀ c, c ≤ sextetCount n.toNat →
      (writeBlock (memory γ) b64 (chars url (region γ bin n) c)).length = (memory γ).length := by
    intro c hc
    apply writeBlock_length
    rw [chars_length (by rw [ctx.xlen]; exact hc)]
    have := ctx.ml; have := ctx.b64fit; omega
  unfold outerLoop
  wp_while (fun τ => EncFix bin n b64 BL ML variant τ ∧
    ∃ i : Nat, (i : Int) ≤ n ∧ τ.loc "bin_pos" = i ∧ τ.loc "b64_pos" = (4 * i / 3 : Nat) ∧
      τ.loc "acc_len" = (8 * i % 6 : Nat) ∧ 0 ≤ τ.loc "acc" ∧ τ.loc "acc" < 2 ^ 32 ∧
      τ.loc "acc" % 2 ^ (8 * i % 6) = byteAt (region γ bin n) (i - 1) % 2 ^ (8 * i % 6) ∧
      τ.glob = withMemory γ (writeBlock (memory γ) b64 (chars url (region γ bin n) (4 * i / 3))))
  case init =>
    refine ⟨hfix, 0, ctx.n0, hbp, hpos, hlen, by omega, by omega, by simp, ?_⟩
    rw [hg]
    simp only [Nat.mul_zero, Nat.zero_div, chars, List.take_zero, List.map_nil]
    rw [writeBlock_nil _ _ (by have := ctx.b64fit; omega), withMemory_self]
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨hfix', i, hi, hbp', hpos', hlen', ha0, ha1, hpend, hg'⟩ hguard
    obtain ⟨hb, hn, h64, hBL, hML, hvar⟩ := hfix'
    wp_eval [hbp', hn] at hguard
    have := ctx.n1
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hc : 4 * i / 3 ≤ sextetCount n.toNat := by rw [sextetCount]; omega
    have hmemτ : τ.glob.arrs "mem" =
        writeBlock (memory γ) b64 (chars url (region γ bin n) (4 * i / 3)) := by
      rw [hg']; exact memory_withMemory _ _
    have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by rw [hmemτ, hlenmem _ hc]
    have hcl := chars_length (url := url) (x := region γ bin n) (c := 4 * i / 3) (by rw [ctx.xlen]; exact hc)
    have hread : (τ.glob.arrs "mem")[(bin + i).toNat]?.getD 0 = byteAt (region γ bin n) i := by
      have := ctx.ml; have := ctx.b64fit; have := ctx.dis; have := ctx.bin0; have := ctx.b640
      have := ctx.binfit
      rw [hmemτ, ← List.getD_eq_getElem?_getD, getD_writeBlock_outside]
      · unfold byteAt; rw [getD_region ⟨ctx.bin0, ctx.n0, ctx.binfit⟩ (by omega)]; rfl
      · rw [hcl]; omega
      · rw [hcl]; omega
    have hbr := byteAt_range ctx.valid i
    have hb1 : (bin + (i : Int)).toNat < (memory γ).length := by have := ctx.binfit; omega
    unfold outerBody
    refine WpD.lassign_seq (v := (τ.loc "acc" * 256 + byteAt (region γ bin n) i) % 2 ^ 32) ?_ ?_
    · wp_eval_omega [hb, hbp', hlenτ]
      have := ctx.bin0
      rw [hread]
      simp (disch := omega) only [Int.emod_eq_of_lt]
      exact ⟨⟨by omega, hb1⟩, by omega⟩
    refine WpD.lassign_seq (v := ((i + 1 : Nat) : Int)) ?_ ?_
    · wp_eval [hbp']
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    refine WpD.lassign_seq (v := ((8 * i % 6 + 8 : Nat) : Int)) ?_ ?_
    · wp_eval [hlen']
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    refine WpD.ok_conseq (drain_ok url (BL := BL) (variant := variant) ctx i hguard _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
    · unfold EncFix; wp_eval; exact ⟨hb, hn, h64, hBL, hML, hvar⟩
    · wp_eval
    · wp_eval [hpos']
    · wp_eval
    · wp_eval; exact Int.emod_nonneg _ (by decide)
    · wp_eval; exact Int.emod_lt_of_pos _ (by decide)
    · wp_eval; exact encAcc_window ctx.valid ha0 hpend
    · wp_eval; exact hg'
    rintro τ' ⟨hfix'', hbp'', hpos'', hlen'', ha0', ha1', hpend', hg''⟩
    exact ⟨hfix'', i + 1, by omega, hbp'', hpos'', hlen'', ha0', ha1', hpend', hg''⟩
  case exit =>
    rintro τ ⟨hfix', i, hi, hbp', hpos', hlen', ha0, ha1, hpend, hg'⟩ hguard
    obtain ⟨hb, hn, h64, hBL, hML, hvar⟩ := hfix'
    wp_eval [hbp', hn] at hguard
    have := ctx.n1
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hin : i = n.toNat := by omega
    subst hin
    have hxl := ctx.xlen
    unfold tailCmd
    by_cases hp : 8 * n.toNat % 6 = 0
    · refine WpD.ite_false (by wp_eval [hlen', hp]; simp) (WpD.skip ?_)
      have e : 4 * n.toNat / 3 = sextetCount n.toNat := by rw [sextetCount]; omega
      refine ⟨⟨hb, hn, h64, hBL, hML, hvar⟩, by rw [hpos', e], ?_⟩
      rw [hg', e, ← hxl, chars_all]
    · have hc : 4 * n.toNat / 3 < sextetCount n.toNat := by
        rw [sextetCount]
        rcases (by omega : n.toNat % 3 = 0 ∨ n.toNat % 3 = 1 ∨ n.toNat % 3 = 2) with h | h | h <;> omega
      have hmemτ : τ.glob.arrs "mem" =
          writeBlock (memory γ) b64 (chars url (region γ bin n) (4 * n.toNat / 3)) := by
        rw [hg']; exact memory_withMemory _ _
      have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by
        rw [hmemτ, hlenmem _ (Nat.le_of_lt hc)]
      have hcl := chars_length (url := url) (x := region γ bin n) (c := 4 * n.toNat / 3)
        (by rw [ctx.xlen] <;> omega)
      have hsx := encTail_sextet (acc := τ.loc "acc") ctx.valid (by rw [hxl] <;> exact hp) (by rw [hxl] <;> exact hpend)
      rw [hxl] at hsx
      have hsr := sextet_range (region γ bin n) (4 * n.toNat / 3)
      refine WpD.ite_true (by wp_eval [hlen']; omega) ?_
      refine WpD.seq_wp (WpD.lcall_returning (mapName_spec url)
        (vs := [sextet (region γ bin n) (4 * n.toNat / 3)]) ?_ (mapName_proc url)
        (by simp [mapProc_params]) hsr ?_)
      · wp_eval [hlen']
        simp (disch := omega) only [Int.emod_eq_of_lt]
        simp only [Int.toNat_natCast, show ((6 : Int) - ((8 * n.toNat % 6 : Nat) : Int)).toNat =
          6 - 8 * n.toNat % 6 by omega]
        rw [land63 _ (Int.emod_nonneg _ (by decide)), Int.emod_emod_of_dvd _ (by decide)]
        rw [← Int.emod_emod_of_dvd _ (show (64 : Int) ∣ 2 ^ 32 by decide)]; exact hsx
      rintro v γ' ⟨rfl, rfl⟩
      simp only [onOk_ok]
      have hcr : 0 ≤ b64Char url (sextet (region γ bin n) (4 * n.toNat / 3)) ∧
          b64Char url (sextet (region γ bin n) (4 * n.toNat / 3)) < 256 := by
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hsr.1
        rw [hk]; exact b64Char_range url k (by omega)
      have := ctx.ml; have := ctx.b64fit; have := ctx.ml1; have := ctx.b640
      refine WpD.store_seq (i := b64 + ((4 * n.toNat / 3 : Nat) : Int))
        (v := b64Char url (sextet (region γ bin n) (4 * n.toNat / 3))) ?_ ?_ (by omega) ?_ ?_
      · wp_eval [h64, hpos']
      · wp_eval
        exact Int.emod_eq_of_lt hcr.1 hcr.2
      · wp_eval [hlenτ]; omega
      refine WpD.lassign (v := ((4 * n.toNat / 3 + 1 : Nat) : Int)) ?_ ?_
      · wp_eval [hpos']
        try simp (disch := omega) only [Int.emod_eq_of_lt]
        omega
      wp_eval
      have e : 4 * n.toNat / 3 + 1 = sextetCount n.toNat := by
        rw [sextetCount]
        rcases (by omega : n.toNat % 3 = 0 ∨ n.toNat % 3 = 1 ∨ n.toNat % 3 = 2) with h | h | h <;> omega
      refine ⟨⟨hb, hn, h64, hBL, hML, hvar⟩, by rw [e], ?_⟩
      rw [hmemτ, hg', ← chars_all, hxl, ← e, chars_succ (by rw [hxl]; omega)]
      have e1 : (b64 + ((4 * n.toNat / 3 : Nat) : Int)).toNat =
          b64.toNat + (chars url (region γ bin n) (4 * n.toNat / 3)).length := by
        rw [hcl]; omega
      rw [e1, writeBlock_snoc (by rw [hcl]; omega)]
      simp only [withMemory, Globals.putArr, Lib.upd_upd_same]

theorem fill_ok (lim : Var) (hlim : lim ≠ "b64_pos") (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 256)
    {γ : Globals} {b64 L : Int} {pre : List Int} (σ : State)
    (hb64 : σ.loc "b64" = b64) (hL : σ.loc lim = L) (hpos : σ.loc "b64_pos" = pre.length)
    (hle : (pre.length : Int) ≤ L) (hL1 : L < 2 ^ 64) (hb0 : 0 ≤ b64)
    (hfit : b64.toNat + L.toNat ≤ (memory γ).length)
    (hg : σ.glob = withMemory γ (writeBlock (memory γ) b64 pre)) :
    WpD P.table Γ (WHILE (BV.ult 64 (V "b64_pos") (V lim))
        ("mem"⟦V "b64" + V "b64_pos"⟧ ::= BV.lit 8 c ;; "b64_pos" ::= BV.add 64 (V "b64_pos") 1))
      (okOnly fun τ => (∀ x : Var, x ≠ "b64_pos" → τ.loc x = σ.loc x) ∧ τ.loc "b64_pos" = L ∧
        τ.glob = withMemory γ (writeBlock (memory γ) b64
          (pre ++ List.replicate (L.toNat - pre.length) c))) σ := by
  wp_while (fun τ => (∀ x : Var, x ≠ "b64_pos" → τ.loc x = σ.loc x) ∧
    ∃ j : Nat, (pre.length + j : Int) ≤ L ∧ τ.loc "b64_pos" = (pre.length + j : Nat) ∧
      τ.glob = withMemory γ (writeBlock (memory γ) b64 (pre ++ List.replicate j c)))
  case init => exact ⟨fun _ _ => rfl, 0, by omega, by simpa using hpos, by simpa using hg⟩
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨hfr, j, hj, hp, hg'⟩ hguard
    have hL' : τ.loc lim = L := by rw [hfr lim hlim, hL]
    have hb' : τ.loc "b64" = b64 := by rw [hfr "b64" (by decide), hb64]
    wp_eval [hp, hL'] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hlenW : (writeBlock (memory γ) b64 (pre ++ List.replicate j c)).length = (memory γ).length := by
      apply writeBlock_length; simp; omega
    have hmemτ : τ.glob.arrs "mem" = writeBlock (memory γ) b64 (pre ++ List.replicate j c) := by
      rw [hg']; exact memory_withMemory _ _
    have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by rw [hmemτ, hlenW]
    refine WpD.store_seq (i := b64 + ((pre.length + j : Nat) : Int)) (v := c) ?_ ?_ (by omega) ?_ ?_
    · wp_eval [hb', hp]
    · wp_eval; exact Int.emod_eq_of_lt hc0 hc1
    · wp_eval [hlenτ]; omega
    refine WpD.lassign (v := ((pre.length + (j + 1) : Nat) : Int)) ?_ ?_
    · wp_eval [hp]
      try simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    wp_eval
    refine ⟨fun x hx => ?_, j + 1, by omega, rfl, ?_⟩
    · simp only [Lib.upd_apply, hx, ite_false]; exact hfr x hx
    · rw [hmemτ, hg']
      have e1 : (b64 + ((pre.length + j : Nat) : Int)).toNat =
          b64.toNat + (pre ++ List.replicate j c).length := by simp; omega
      rw [e1, writeBlock_snoc (by simp; omega)]
      simp only [withMemory, Globals.putArr, Lib.upd_upd_same, List.append_assoc,
        List.replicate_succ', List.singleton_append]
  case exit =>
    rintro τ ⟨hfr, j, hj, hp, hg'⟩ hguard
    have hL' : τ.loc lim = L := by rw [hfr lim hlim, hL]
    wp_eval [hp, hL'] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    refine ⟨hfr, by rw [hp]; omega, ?_⟩
    rw [hg', show L.toNat - pre.length = j by omega]

theorem upd_self_eq {f : Var → Int} {a : Var} {v : Int} (h : f a = v) : upd f a v = f := by
  rw [← h]; exact Lib.upd_eta

/-- codecs.c:203-209: `b64_len` is the length of the text. -/
theorem b64len_ok {variant n : Int} (hv : ValidVariant variant) (hn0 : 0 ≤ n) (hn1 : n < 2 ^ 64)
    (hnb : n / 3 ≤ 4611686018427387902) (σ : State)
    (hr : σ.loc "remainder" = n - 3 * (n / 3)) (hl : σ.loc "b64_len" = n / 3 * 4)
    (hvar : σ.loc "variant" = variant) :
    WpD P.table Γ (WHEN (!? (BV.eq 64 (V "remainder") 0)) (
      IF (BV.eq 32 (BV.band 32 (V "variant") 2) 0) (
        "b64_len" ::= BV.add 64 (V "b64_len") 4) (
        "b64_len" ::= BV.add 64 (V "b64_len") (BV.add 64 2 (BV.lshr 64 (V "remainder") 1)))))
      (okOnly fun τ => τ = σ.updLocal "b64_len" (b64Length variant n.toNat)) σ := by
  have hn : n = (n.toNat : Int) := (Int.toNat_of_nonneg hn0).symm
  simp only [ValidVariant, VARIANT_ORIGINAL, VARIANT_ORIGINAL_NO_PADDING, VARIANT_URLSAFE,
    VARIANT_URLSAFE_NO_PADDING] at hv
  wp_vc [hr, hl, hvar]
  generalize n.toNat = N at hn
  subst hn
  have hr3 : (N : Int) - 3 * (N / 3) = ((N % 3 : Nat) : Int) := by omega
  rw [hr3]
  have hNr : N % 3 < 3 := Nat.mod_lt _ (by decide)
  have hNq : N = 3 * (N / 3) + N % 3 := by omega
  generalize N % 3 = r at hNr hNq
  rcases hv with rfl | rfl | rfl | rfl <;>
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    · simp (disch := omega) only [Int.emod_eq_of_lt]
      simp [b64Length, sextetCount, padLength, padded, VARIANT_ORIGINAL, VARIANT_URLSAFE]
      first
        | (congr 1; omega)
        | (rw [upd_self_eq (by rw [hl]; omega)])

theorem bin2base64_ok : ProcWp Γ Bin2base64.contract P.table "sodium_bin2base64" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [b64, ML, bin, n, variant],
    ⟨hv, ⟨hn0, hn1⟩, hnb, hml, ⟨hml0, hml1⟩, hbinv, hb64v, hdis, hvalid⟩ =>
  simp only at hbinv hb64v hvalid hml
  simp only [RegionValid] at hbinv hb64v
  clear hlen hpre
  simp only [sodium_bin2base64, sodium_bin2base64Body, Bin2base64.contract, ReturnSpec.toContract,
    Bin2base64.spec]
  wp_steps
  wp_call
  case pre => exact hv
  case post =>
  rintro γ' hγ
  subst γ'
  have hnb' : n / 3 ≤ 4611686018427387902 := by simp only [SIZE_MAX] at hnb; omega
  clear hnb
  refine WpD.lassign_seq (v := n / 3) ?_ ?_
  · wp_eval
    simp (disch := omega) only [Int.emod_eq_of_lt]
  refine WpD.ite_false_seq ?_ (WpD.skip_seq ?_)
  · wp_eval; omega
  refine WpD.lassign_seq (v := n - 3 * (n / 3)) ?_ ?_
  · wp_eval
    simp (disch := omega) only [Int.emod_eq_of_lt]
  refine WpD.lassign_seq (v := n / 3 * 4) ?_ ?_
  · wp_eval
    simp (disch := omega) only [Int.emod_eq_of_lt]
  refine WpD.seq_ok (b64len_ok hv hn0 hn1 hnb' _ (by wp_eval) (by wp_eval) (by wp_eval)) ?_
  rintro τ rfl
  refine WpD.ite_false_seq ?_ (WpD.skip_seq ?_)
  · wp_eval
    simp (disch := omega) only [Int.emod_eq_of_lt]
    omega
  have hurl : ∀ σ : State, σ.loc "variant" = variant →
      evalBExpr (!? (BV.eq 32 (BV.band 32 (V "variant") 4) 0)) σ = .ok (urlsafe variant) := by
    intro σ hσ
    simp only [ValidVariant, VARIANT_ORIGINAL, VARIANT_ORIGINAL_NO_PADDING, VARIANT_URLSAFE,
      VARIANT_URLSAFE_NO_PADDING] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> wp_eval [hσ] <;> decide
  refine WpD.ite_seq (hurl _ (by wp_eval)) ?_
  rw [show (if urlsafe variant then _ else _) =
    (outerLoop (urlsafe variant) ;; tailCmd (urlsafe variant)) by cases urlsafe variant <;> rfl]
  have hxl := region_length (state := γ) (base := bin) (length := n) ⟨hbinv.1, hn0, hbinv.2.2⟩
  have hsc : sextetCount n.toNat ≤ b64Length variant n.toNat := by
    simp only [b64Length]; omega
  have ctx : EncCtx γ bin n b64 ML :=
    ⟨hvalid, hn0, hn1, hxl, hbinv.1, hbinv.2.2, hb64v.1, hb64v.2.2, by omega, hml1, hdis⟩
  refine WpD.seq_ok (enc_ok (urlsafe variant) (BL := b64Length variant n.toNat)
    (variant := variant) ctx _ ?_ (by wp_eval) (by wp_eval) (by wp_eval) (by wp_eval) (by wp_eval)) ?_
  · unfold EncFix; wp_eval
  rintro τ ⟨⟨hb, hn, h64, hBL, hML, hvar⟩, hpos, hg⟩
  refine WpD.ite_false_seq ?_ (WpD.skip_seq ?_)
  · wp_eval [hpos, hBL]
    simp (disch := omega) only [Int.emod_eq_of_lt]
    omega
  have hml' := hml
  have hlenE : ((sextets (region γ bin n)).map (b64Char (urlsafe variant))).length =
      sextetCount n.toNat := by simp [sextets_length, hxl]
  have f1 : τ.loc "b64_pos" = ((sextets (region γ bin n)).map (b64Char (urlsafe variant))).length := by
    rw [hpos, hlenE]
  have f2 : (((sextets (region γ bin n)).map (b64Char (urlsafe variant))).length : Int) ≤
      (b64Length variant n.toNat : Int) := by rw [hlenE]; exact_mod_cast hsc
  have f3 : (b64Length variant n.toNat : Int) < 2 ^ 64 := by omega
  have f4 : b64.toNat + (b64Length variant n.toNat : Int).toNat ≤ (memory γ).length := by
    rw [Int.toNat_natCast]; omega
  refine WpD.seq_ok (fill_ok "b64_len" (by decide) 61 (by decide) (by decide) τ h64 hBL
    f1 f2 f3 hb64v.1 f4 hg) ?_
  rintro τ₂ ⟨hfr, hpos₂, hg₂⟩
  have hE : (sextets (region γ bin n)).map (b64Char (urlsafe variant)) ++
      List.replicate ((b64Length variant n.toNat : Int).toNat -
        ((sextets (region γ bin n)).map (b64Char (urlsafe variant))).length) 61 =
      b64Encode variant (region γ bin n) := by
    rw [hlenE, Int.toNat_natCast]; simp [b64Encode, b64Length, hxl]
  rw [hE] at hg₂
  have hEl : (b64Encode variant (region γ bin n)).length = b64Length variant n.toNat := by
    simp [b64Encode, sextets_length, hxl, b64Length]
  have hb64' : τ₂.loc "b64" = b64 := by rw [hfr "b64" (by decide), h64]
  have hML' : τ₂.loc "b64_maxlen" = ML := by rw [hfr "b64_maxlen" (by decide), hML]
  have hmemτ : τ₂.glob.arrs "mem" = writeBlock (memory γ) b64 (b64Encode variant (region γ bin n)) := by
    rw [hg₂]; exact memory_withMemory _ _
  have hlenτ : (τ₂.glob.arrs "mem").length = (memory γ).length := by
    rw [hmemτ, writeBlock_length]; rw [hEl]; omega
  refine WpD.store_seq (i := b64 + b64Length variant n.toNat) (v := 0) ?_ ?_ (by omega) ?_ ?_
  · wp_eval [hb64', hpos₂]
  · rfl
  · wp_eval [hlenτ]; omega
  refine WpD.lassign_seq (v := ((b64Length variant n.toNat + 1 : Nat) : Int)) ?_ ?_
  · wp_eval [hpos₂]
    try simp (disch := omega) only [Int.emod_eq_of_lt]
    omega
  refine WpD.seq_ok (fill_ok "b64_maxlen" (by decide) 0 (by decide) (by decide) _ (γ := γ)
    (pre := b64Encode variant (region γ bin n) ++ [0]) (by wp_eval [hb64']) (by wp_eval [hML'])
    (by wp_eval; simp [hEl]) (by simp [hEl]; omega) hml1 hb64v.1 (by omega) ?_) ?_
  · wp_eval
    rw [hmemτ, hg₂]
    have e1 : (b64 + (b64Length variant n.toNat : Int)).toNat =
        b64.toNat + (b64Encode variant (region γ bin n)).length := by rw [hEl]; omega
    rw [e1, writeBlock_snoc (by rw [hEl]; omega)]
    simp only [withMemory, Globals.putArr, Lib.upd_upd_same]
  rintro τ₃ ⟨hfr₃, hpos₃, hg₃⟩
  refine WpD.retv (v := b64) (by wp_eval [hfr₃ "b64" (by decide), hb64']) ?_
  wp_eval
  rw [hg₃]
  congr 2
  have e2 : (ML.toNat - (b64Encode variant (region γ bin n) ++ [0]).length) =
      ML.toNat - b64Length variant n.toNat - 1 := by simp [hEl]; omega
  rw [e2, List.append_assoc, show ML.toNat - b64Length variant n.toNat =
    ML.toNat - b64Length variant n.toNat - 1 + 1 by omega, List.replicate_succ]
  rfl

end SodiumRef

theorem sodium_sodium_bin2base64_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.Bin2base64.contract Sodium.Specs.library.table "sodium_bin2base64" :=
  SodiumRef.bin2base64_ok
