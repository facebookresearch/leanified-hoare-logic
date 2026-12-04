set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.ClibMain.HeatshrinkMain.program.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem bvT_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp [BV.binaryTotal, Lib.bvBinop_add]

theorem bvN_def (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal

theorem memory_withMemory (state : Globals) (c : List Int) : memory (withMemory state c) = c := by
  simp [memory, withMemory, Globals.putArr, upd]

theorem writeBlock_length {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem getD_writeBlock_inside {contents cells : List Int} {base : Int} {offset : Nat}
    (fits : base.toNat + cells.length ≤ contents.length) (inside : offset < cells.length) :
    (writeBlock contents base cells)[base.toNat + offset]?.getD 0 = cells[offset]?.getD 0 := by
  have prefixLength : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  simp only [writeBlock, List.append_assoc]
  rw [List.getElem?_append_right (by omega), prefixLength, Nat.add_sub_cancel_left,
    List.getElem?_append_left inside]

theorem getD_writeBlock_outside {contents cells : List Int} {base : Int} {address : Nat}
    (fits : base.toNat + cells.length ≤ contents.length)
    (outside : address < base.toNat ∨ base.toNat + cells.length ≤ address) :
    (writeBlock contents base cells)[address]?.getD 0 = contents[address]?.getD 0 := by
  have takeLength : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  simp only [writeBlock]
  rcases outside with below | above
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt below]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega),
      List.length_append, takeLength, List.getElem?_drop]
    congr 2
    omega

theorem region_writeBlock_self {state : Globals} {base : Int} {cells : List Int}
    (fits : base.toNat + cells.length ≤ (memory state).length) :
    region (withMemory state (writeBlock (memory state) base cells)) base cells.length = cells := by
  have prefixLength : ((memory state).take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  rw [region, memory_withMemory, writeBlock, List.append_assoc, List.drop_left' prefixLength,
    Int.toNat_natCast, List.take_left' rfl]

theorem region_writeBlock_apart {state : Globals} {base other length : Int} {cells : List Int}
    (baseNonneg : 0 ≤ base) (otherNonneg : 0 ≤ other) (_lengthNonneg : 0 ≤ length)
    (fits : base.toNat + cells.length ≤ (memory state).length)
    (apart : Disjoint base cells.length other length) :
    region (withMemory state (writeBlock (memory state) base cells)) other length =
      region state other length := by
  unfold region
  rw [memory_withMemory]
  apply List.ext_getElem?
  intro index
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · unfold Disjoint at apart
    unfold writeBlock
    by_cases below : other.toNat + index < base.toNat
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take]
      simp [below]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      simp only [List.length_append, List.length_take]
      congr 1
      omega
  · rfl

theorem decSize : Decoder.size = 296 := by decide

theorem encSize : Encoder.size = 1035 := by decide

theorem dec_cells_length (d : Dec) : d.cells.length = 8 + d.input.length + d.window.length := by
  simp [Dec.cells]; omega

theorem enc_cells_length (e : Enc) : e.cells.length = 11 + e.index.length + e.buffer.length := by
  simp [Enc.cells]; omega

theorem decOf_putDec {state : Globals} {hsd : Int} {d : Dec}
    (block : DecoderBlock state hsd) (input : d.input.length = 32)
    (window : d.window.length = 256) :
    decOf (putDec state hsd d) hsd = d := by
  obtain ⟨_, base, -, fits⟩ := block
  have length : d.cells.length = 296 := by simp [Dec.cells, input, window]
  rw [decSize] at fits
  have read : region (putDec state hsd d) hsd Decoder.size = d.cells := by
    have := region_writeBlock_self (state := state) (base := hsd) (cells := d.cells)
      (by rw [length]; omega)
    rw [length] at this
    rw [decSize]; exact this
  rw [decOf, read]
  obtain ⟨_, _, _, _, _, _, _, _, input', window'⟩ := d
  simp only at input window
  simp [Dec.ofCells, Dec.cells, input, window, List.take_of_length_le]

theorem encOf_lengths {state : Globals} {hse : Int} (block : EncoderBlock state hse) :
    (encOf state hse).index.length = 512 ∧ (encOf state hse).buffer.length = 512 ∧
      (encOf state hse).cells = region state hse Encoder.size := by
  rcases block with ⟨-, baseNonnegative, sizeNonnegative, within⟩
  have sizeEq : Encoder.size.toNat = 1035 := by decide
  have regionLength : (region state hse Encoder.size).length = 1035 := by
    simp only [region, List.length_take, List.length_drop]
    omega
  unfold encOf
  generalize region state hse Encoder.size = cells at regionLength ⊢
  match cells, regionLength with
  | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: rest, length =>
    simp only [List.length_cons] at length
    have tail : (rest.drop 512).take 512 = rest.drop 512 := by
      rw [List.take_of_length_le]; simp; omega
    refine ⟨?_, ?_, ?_⟩
    · simp [Enc.ofCells]; omega
    · simp [Enc.ofCells]; omega
    · simp only [Enc.cells, Enc.ofCells]
      simp only [show (523 : Nat) = 11 + 512 from rfl, ← List.drop_drop]
      simp [tail]

theorem encOf_putEnc {state : Globals} {hse : Int} {e : Enc}
    (block : EncoderBlock state hse) (index : e.index.length = 512)
    (buffer : e.buffer.length = 512) :
    encOf (putEnc state hse e) hse = e := by
  obtain ⟨_, base, -, fits⟩ := block
  have length : e.cells.length = 1035 := by simp [Enc.cells, index, buffer]
  rw [encSize] at fits
  have read : region (putEnc state hse e) hse Encoder.size = e.cells := by
    have := region_writeBlock_self (state := state) (base := hse) (cells := e.cells)
      (by rw [length]; omega)
    rw [length] at this
    rw [encSize]; exact this
  rw [encOf, read]
  cases e
  simp_all [Enc.ofCells, Enc.cells, List.take_of_length_le]

theorem add64_one {position : Int} (nonnegative : 0 ≤ position)
    (below : position + 1 < 18446744073709551616) :
    BV.binaryTotal 64 .add position 1 = position + 1 := by
  rw [bvT_add, show (2 : Int) ^ 64 = 18446744073709551616 by rfl]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- One `emitByte`: the counter advances, the byte lands at the old counter. -/
theorem emitByte_effect {contents : List Int} {buf outputSize value : Int}
    (counterInside : 0 ≤ outputSize ∧ outputSize.toNat < contents.length)
    (countRange : 0 ≤ contents.getD outputSize.toNat 0 ∧
      contents.getD outputSize.toNat 0 + 1 < 18446744073709551616)
    (byteInside : 0 ≤ buf + contents.getD outputSize.toNat 0 ∧
      (buf + contents.getD outputSize.toNat 0).toNat < contents.length)
    (apart : (buf + contents.getD outputSize.toNat 0).toNat ≠ outputSize.toNat) :
    let after := emitByte contents buf outputSize value
    let start := (buf + contents.getD outputSize.toNat 0).toNat
    after.length = contents.length ∧
      after.getD outputSize.toNat 0 = contents.getD outputSize.toNat 0 + 1 ∧
      after.getD start 0 = BV.norm 8 value ∧
      ∀ address : Nat, address ≠ outputSize.toNat → address ≠ start →
        after.getD address 0 = contents.getD address 0 := by
  intro after start
  have counted : BV.binaryTotal 64 .add (contents.getD outputSize.toNat 0) 1 =
      contents.getD outputSize.toNat 0 + 1 := add64_one countRange.1 countRange.2
  simp only [after, start, emitByte, counted]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne apart,
      List.getElem?_set_self counterInside.2]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using byteInside.2)]
    rfl
  · intro address notCounter notStart
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm notStart),
      List.getElem?_set_ne (Ne.symm notCounter), ← List.getD_eq_getElem?_getD]

theorem emitBytes_effect {contents bytes : List Int} {buf outputSize : Int}
    (counterInside : 0 ≤ outputSize ∧ outputSize.toNat < contents.length)
    (countRange : 0 ≤ contents.getD outputSize.toNat 0 ∧
      contents.getD outputSize.toNat 0 + bytes.length < 18446744073709551616)
    (bytesInside : 0 ≤ buf + contents.getD outputSize.toNat 0 ∧
      (buf + contents.getD outputSize.toNat 0).toNat + bytes.length ≤ contents.length)
    (counterNotBytes : Disjoint outputSize 1 (buf + contents.getD outputSize.toNat 0) bytes.length) :
    let after := emitBytes contents buf outputSize bytes
    let start := (buf + contents.getD outputSize.toNat 0).toNat
    after.length = contents.length ∧
      after.getD outputSize.toNat 0 = contents.getD outputSize.toNat 0 + bytes.length ∧
      (after.drop start).take bytes.length = bytes.map (BV.norm 8) ∧
      ∀ address : Nat, address ≠ outputSize.toNat →
        (address < start ∨ start + bytes.length ≤ address) →
        after.getD address 0 = contents.getD address 0 := by
  induction bytes generalizing contents with
  | nil =>
      intro after start
      refine ⟨rfl, by simp [after, emitBytes], by simp, fun _ _ _ => rfl⟩
  | cons value rest ih =>
      intro after start
      unfold Disjoint at counterNotBytes
      simp only [List.length_cons] at countRange bytesInside counterNotBytes ⊢
      push_cast at countRange counterNotBytes ⊢
      have apart : (buf + contents.getD outputSize.toNat 0).toNat ≠ outputSize.toNat := by
        omega
      obtain ⟨length₁, counter₁, byte₁, frame₁⟩ :=
        emitByte_effect (value := value) counterInside (by omega) (by omega) apart
      obtain ⟨length₂, counter₂, block₂, frame₂⟩ :=
        @ih (emitByte contents buf outputSize value) (by omega) (by rw [counter₁]; omega)
          (by rw [counter₁]; omega) (by unfold Disjoint; rw [counter₁]; omega)
      have next : (buf + (emitByte contents buf outputSize value).getD outputSize.toNat 0).toNat =
          start + 1 := by
        rw [counter₁]; simp only [start]; omega
      rw [next] at block₂ frame₂
      have atStart : after.getD start 0 = BV.norm 8 value := by
        rw [← byte₁]
        exact frame₂ start (by simp only [start]; omega) (Or.inl (by omega))
      have startInside : start < after.length := by
        simp only [after, emitBytes]; rw [length₂, length₁]; simp only [start]; omega
      refine ⟨by simp only [after, emitBytes]; rw [length₂, length₁], ?_, ?_, ?_⟩
      · simp only [after, emitBytes]; rw [counter₂, counter₁]; omega
      · rw [List.drop_eq_getElem_cons startInside, List.take_succ_cons, List.map_cons]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem startInside] at atStart
        simp only [Option.getD_some] at atStart
        rw [atStart]
        exact congrArg _ block₂
      · intro address notCounter outside
        have notStart : address ≠ start := by omega
        rw [← frame₁ address notCounter notStart]
        exact frame₂ address notCounter (by omega)

end HS
namespace HS
open LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

theorem bvx_norm (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := by
  simp only [BV.norm, Lib.val_ofVal]

theorem bvx_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_add]

theorem bvx_sub (w : Nat) (a b : Int) : BV.binaryTotal w .sub a b = (a - b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_sub]

theorem bvx_and (w : Nat) (a b : Int) :
    BV.binaryTotal w .and a b = (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_and]

theorem bvx_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_or]

theorem bvx_shl (w : Nat) (a b : Int) :
    BV.binaryTotal w .shl a b = a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_shl]

theorem bvx_ult (w : Nat) (a b : Int) :
    BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) := by
  simp only [BV.relation, Lib.bvCmp_ult]

theorem bvx_val_range {w : Nat} (x : BitVec w) : 0 ≤ LHL.BV.val x ∧ LHL.BV.val x < 2 ^ w := by
  have bound := x.isLt
  refine ⟨Int.natCast_nonneg _, ?_⟩
  change ((x.toNat : Nat) : Int) < 2 ^ w
  exact_mod_cast bound

theorem bvx_norm_range (w : Nat) (v : Int) : 0 ≤ BV.norm w v ∧ BV.norm w v < 2 ^ w :=
  bvx_val_range _

theorem bvx_apply_range {w : Nat} {op : BvBinOp} {a b v : Int}
    (h : BvBinOp.apply w op a b = .ok v) : 0 ≤ v ∧ v < 2 ^ w := by
  cases op <;> simp only [BvBinOp.apply, Except.ok.injEq] at h <;> (try split at h) <;>
    first | (subst h; exact bvx_val_range _) | (simp at h; done) |
      (simp only [Except.ok.injEq] at h; subst h; exact bvx_val_range _)

theorem bvx_range (w : Nat) (op : BvBinOp) (a b : Int) :
    0 ≤ BV.binaryTotal w op a b ∧ BV.binaryTotal w op a b < 2 ^ w := by
  have positive : (0 : Int) < 2 ^ w := by exact_mod_cast Nat.two_pow_pos w
  unfold BV.binaryTotal
  rcases h : BvBinOp.apply w op a b with k | v
  · exact ⟨Int.le_refl 0, positive⟩
  · exact bvx_apply_range h

namespace Format

/-- The eight bits of a byte, most significant first. -/
def byteBits (byte : Int) : List Bool :=
  [7, 6, 5, 4, 3, 2, 1, 0].map fun shift => byte.toNat.testBit shift

/-- The bits of a byte stream, each byte most significant bit first. -/
def streamBits (bytes : List Int) : List Bool := bytes.flatMap byteBits

/-- The value of a bit list read most significant bit first. -/
def bitsValue (bits : List Bool) : Nat :=
  bits.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) 0

/-- The low `width` bits of `value`, most significant first. -/
def natBits (width value : Nat) : List Bool :=
  (List.range width).reverse.map value.testBit

inductive Symbol where
  | literal (byte : Nat)
  | backref (distance length : Nat)
  deriving Repr, DecidableEq

/-- A symbol the format can carry. -/
def Symbol.Valid : Symbol → Prop
  | .literal byte => byte < 256
  | .backref distance length => 1 ≤ distance ∧ distance ≤ 256 ∧ 1 ≤ length ∧ length ≤ 16

def Symbol.bits : Symbol → List Bool
  | .literal byte => true :: natBits 8 byte
  | .backref distance length =>
      false :: (natBits 8 (distance - 1) ++ natBits 4 (length - 1))

def symbolsBits (symbols : List Symbol) : List Bool := symbols.flatMap Symbol.bits

/-- `count` bytes appended one at a time, each copied from `distance` back. -/
def copyBack (history : List Int) (distance : Nat) : Nat → List Int
  | 0 => history
  | count + 1 =>
      copyBack (history ++ [history.getD (history.length - distance) 0]) distance count

def Symbol.apply (history : List Int) : Symbol → List Int
  | .literal byte => history ++ [Int.ofNat byte]
  | .backref distance length => copyBack history distance length

/-- The history after a sequence of symbols. -/
def applyAll (history : List Int) (symbols : List Symbol) : List Int :=
  symbols.foldl Symbol.apply history

/-- The 256 zero bytes before the first output byte. -/
def initialWindow : List Int := List.replicate 256 0

/-- The output of a sequence of symbols, without the initial window. -/
def expand (symbols : List Symbol) : List Int :=
  (applyAll initialWindow symbols).drop 256

/-- Decode symbols greedily from `bits` onto `history`; stop at the first
incomplete symbol and return the history and the unread bits. -/
def decodeFrom : List Bool → List Int → List Int × List Bool
  | true :: b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest, history =>
      decodeFrom rest
        (history ++ [Int.ofNat (bitsValue [b7, b6, b5, b4, b3, b2, b1, b0])])
  | false :: i7 :: i6 :: i5 :: i4 :: i3 :: i2 :: i1 :: i0 :: l3 :: l2 :: l1 :: l0 :: rest,
      history =>
      decodeFrom rest
        (copyBack history (bitsValue [i7, i6, i5, i4, i3, i2, i1, i0] + 1)
          (bitsValue [l3, l2, l1, l0] + 1))
  | bits, history => (history, bits)

/-- The output of a stream and its unread trailing bits. -/
def decode (stream : List Int) : List Int × List Bool :=
  let decoded := decodeFrom (streamBits stream) initialWindow
  (decoded.1.drop 256, decoded.2)

/-- `stream` is a heatshrink stream (window 8, lookahead 4) of `output`: bytes
whose symbols produce `output`, followed by zero padding shorter than a byte. -/
def Decodes (stream output : List Int) : Prop :=
  (∀ byte ∈ stream, 0 ≤ byte ∧ byte < 256) ∧
    (decode stream).1 = output ∧
    (decode stream).2.length < 8 ∧
    ∀ bit ∈ (decode stream).2, bit = false

instance (stream output : List Int) : Decidable (Decodes stream output) := by
  unfold Decodes; infer_instance

/-- A copy only appends to the history. -/
theorem copyBack_prefix (distance : Nat) :
    ∀ (count : Nat) (history : List Int), history <+: copyBack history distance count
  | 0, history => List.prefix_refl history
  | count + 1, history =>
      (List.prefix_append history _).trans (copyBack_prefix distance count _)

/-- A symbol only appends to the history. -/
theorem apply_prefix (history : List Int) (symbol : Symbol) :
    history <+: symbol.apply history := by
  cases symbol with
  | literal byte => exact List.prefix_append history _
  | backref distance length => exact copyBack_prefix distance length history

/-- Symbols only append to the history. -/
theorem applyAll_prefix :
    ∀ (history : List Int) (symbols : List Symbol), history <+: applyAll history symbols
  | history, [] => List.prefix_refl history
  | history, symbol :: symbols =>
      (apply_prefix history symbol).trans (applyAll_prefix (symbol.apply history) symbols)

theorem applyAll_initial (symbols : List Symbol) :
    applyAll initialWindow symbols = initialWindow ++ expand symbols := by
  obtain ⟨rest, hrest⟩ := applyAll_prefix initialWindow symbols
  have hlen : initialWindow.length = 256 := List.length_replicate
  simp only [expand, ← hrest, ← hlen, List.drop_left]

theorem mod_two_pow_succ (v w : Nat) :
    v % 2 ^ (w + 1) = (if v.testBit w then 1 else 0) * 2 ^ w + v % 2 ^ w := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ w) with h | h <;> simp [h] <;> omega

theorem foldl_natBits (acc width value : Nat) :
    (natBits width value).foldl (fun acc bit => 2 * acc + if bit then 1 else 0) acc
      = acc * 2 ^ width + value % 2 ^ width := by
  induction width generalizing acc with
  | zero => simp [natBits, Nat.mod_one]
  | succ w ih =>
    have hbits : natBits (w + 1) value = value.testBit w :: natBits w value := by
      simp [natBits, List.range_succ]
    rw [hbits, List.foldl_cons, ih, mod_two_pow_succ, Nat.pow_succ]
    cases value.testBit w <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.one_mul,
        Nat.zero_add, Nat.add_mul, Nat.mul_comm 2 acc, Nat.mul_assoc,
        Nat.mul_comm 2 (2 ^ w)] <;> omega

theorem bitsValue_natBits {width value : Nat} (fits : value < 2 ^ width) :
    bitsValue (natBits width value) = value := by
  rw [bitsValue, foldl_natBits, Nat.mod_eq_of_lt fits]
  simp

theorem byteBits_natBits {byte : Int} (nonneg : 0 ≤ byte) (below : byte < 256) :
    byteBits byte = natBits 8 byte.toNat := by
  simp [byteBits, natBits, List.range_succ]

theorem copyBack_length (history : List Int) (distance count : Nat) :
    (copyBack history distance count).length = history.length + count := by
  induction count generalizing history with
  | zero => rfl
  | succ count ih =>
      simp only [copyBack, ih, List.length_append, List.length_singleton]
      omega

/-- Copying back only appends to the history. -/
theorem copyBack_grows (history : List Int) (distance count : Nat) :
    ∃ suffix, copyBack history distance count = history ++ suffix := by
  induction count generalizing history with
  | zero => exact ⟨[], by simp [copyBack]⟩
  | succ count ih =>
      obtain ⟨suffix, h⟩ := ih (history ++ [history.getD (history.length - distance) 0])
      exact ⟨_ :: suffix, by rw [copyBack, h, List.append_assoc, List.singleton_append]⟩

theorem decodeFrom_grows (bits : List Bool) (history : List Int) :
    ∃ suffix, (decodeFrom bits history).1 = history ++ suffix := by
  fun_induction decodeFrom bits history with
  | case1 b7 b6 b5 b4 b3 b2 b1 b0 rest history ih =>
      obtain ⟨suffix, h⟩ := ih
      exact ⟨_ :: suffix, by rw [h, List.append_assoc, List.singleton_append]⟩
  | case2 i7 i6 i5 i4 i3 i2 i1 i0 l3 l2 l1 l0 rest history ih =>
      obtain ⟨suffix, h⟩ := ih
      obtain ⟨suffix', h'⟩ := copyBack_grows history
        (bitsValue [i7, i6, i5, i4, i3, i2, i1, i0] + 1) (bitsValue [l3, l2, l1, l0] + 1)
      exact ⟨suffix' ++ suffix, by rw [h, h', List.append_assoc]⟩
  | case3 bits history _ _ => exact ⟨[], by simp⟩

theorem decodeFrom_short {bits : List Bool} (history : List Int)
    (shortLiteral : ∀ rest, bits = true :: rest → rest.length < 8)
    (shortBackref : ∀ rest, bits = false :: rest → rest.length < 12) :
    decodeFrom bits history = (history, bits) := by
  unfold decodeFrom
  split
  · exact absurd (shortLiteral _ rfl) (by simp)
  · exact absurd (shortBackref _ rfl) (by simp)
  · rfl

theorem natBits_length (width value : Nat) : (natBits width value).length = width := by
  simp [natBits]

theorem decodeFrom_symbol {symbol : Symbol} (valid : symbol.Valid) (rest : List Bool)
    (history : List Int) :
    decodeFrom (symbol.bits ++ rest) history = decodeFrom rest (symbol.apply history) := by
  cases symbol <;> simp only [Symbol.bits, Symbol.apply, List.cons_append]
  case literal byte =>
    have value := bitsValue_natBits (width := 8) (value := byte)
      (by simpa [Symbol.Valid] using valid)
    have length := natBits_length 8 byte
    generalize natBits 8 byte = bits at value length
    match bits, length with
    | [b7, b6, b5, b4, b3, b2, b1, b0], _ =>
      simp only [List.cons_append, List.nil_append, decodeFrom, value]
  case backref distance count =>
    obtain ⟨hd₁, hd₂, hc₁, hc₂⟩ : 1 ≤ distance ∧ distance ≤ 256 ∧ 1 ≤ count ∧ count ≤ 16 := valid
    have index := bitsValue_natBits (width := 8) (value := distance - 1) (by omega)
    have len := bitsValue_natBits (width := 4) (value := count - 1) (by omega)
    have indexLength := natBits_length 8 (distance - 1)
    have lenLength := natBits_length 4 (count - 1)
    generalize natBits 8 (distance - 1) = indexBits at index indexLength
    generalize natBits 4 (count - 1) = lenBits at len lenLength
    match indexBits, indexLength, lenBits, lenLength with
    | [i7, i6, i5, i4, i3, i2, i1, i0], _, [l3, l2, l1, l0], _ =>
      simp only [List.cons_append, List.nil_append, decodeFrom, index, len]
      congr <;> omega

theorem decodeFrom_symbols {symbols : List Symbol} (valid : ∀ symbol ∈ symbols, symbol.Valid)
    (rest : List Bool) (history : List Int) :
    decodeFrom (symbolsBits symbols ++ rest) history = decodeFrom rest (applyAll history symbols) := by
  induction symbols generalizing history with
  | nil => simp [symbolsBits, applyAll]
  | cons symbol symbols ih =>
    have hSymbol := valid symbol (by simp)
    have hTail : ∀ s ∈ symbols, s.Valid := fun s hs => valid s (by simp [hs])
    simp only [symbolsBits, List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [decodeFrom_symbol hSymbol, ih hTail]
    rfl

theorem natBits_succ_double (n acc : Nat) (b : Bool) :
    natBits (n + 1) (2 * acc + if b then 1 else 0) = natBits n acc ++ [b] := by
  unfold natBits
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_reverse,
    List.map_reverse, List.map_map]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.testBit_succ]
    congr 1
    cases b <;> simp <;> omega
  · cases b <;> simp [Nat.testBit_zero] <;> omega

theorem natBits_foldl (bits : List Bool) (n acc : Nat) :
    natBits (n + bits.length) (bits.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) acc) =
      natBits n acc ++ bits := by
  induction bits generalizing n acc with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, List.length_cons, Nat.add_comm bs.length 1, ← Nat.add_assoc, ih,
      natBits_succ_double, List.append_assoc, List.singleton_append]

theorem natBits_bitsValue {bits : List Bool} {width : Nat} (length : bits.length = width) :
    natBits width (bitsValue bits) = bits := by
  subst length
  have h := natBits_foldl bits 0 0
  rw [Nat.zero_add] at h
  rw [bitsValue, h]
  simp [natBits]

end Format
section FmtSection
open Format

/-- The input as the search sees it: 256 zero bytes, then the input. -/
def virtualInput (input : List Int) : List Int := initialWindow ++ input

/-- The buffer holds `virtualInput input` from position `base`, up to the end
of the input area, and the input area ends at the end of `input`. -/
def BufferHolds (e : Enc) (input : List Int) (base : Nat) : Prop :=
  (base : Int) + e.inputSize = input.length ∧
    ∀ j : Nat, (j : Int) < 256 + e.inputSize →
      e.buffer.getD j 0 = (virtualInput input).getD (base + j) 0

/-- A back-reference the encoder may emit at input position `position`: in
range, at least 2 bytes long, within the input, and copying (one byte at a
time, so overlap is allowed) the bytes `distance` back, pre-history included. -/
def MatchAt (input : List Int) (position distance length : Nat) : Prop :=
  1 ≤ distance ∧ distance ≤ 256 ∧ 2 ≤ length ∧ length ≤ 16 ∧
    position + length ≤ input.length ∧
    ∀ i : Nat, i < length →
      (virtualInput input).getD (256 + position + i) 0 =
        (virtualInput input).getD (256 + position + i - distance) 0

/-- Symbols the encoder emits: valid, and back-references at least 2 long. -/
def EncSymbols (symbols : List Symbol) : Prop :=
  ∀ symbol ∈ symbols, symbol.Valid ∧
    ∀ distance length, symbol = .backref distance length → 2 ≤ length

/-- Copying `count` bytes `distance` back from a prefix of `bytes` rebuilds the next `count`
bytes of `bytes` when each of them equals the one `distance` before it. -/
theorem copyBack_take {bytes : List Int} {distance : Nat} :
    ∀ (start count : Nat), distance ≤ start → 1 ≤ distance → start + count ≤ bytes.length →
      (∀ i : Nat, i < count → bytes.getD (start + i) 0 = bytes.getD (start + i - distance) 0) →
      copyBack (bytes.take start) distance count = bytes.take (start + count)
  | start, 0, _, _, _, _ => rfl
  | start, count + 1, reach, positive, inside, repeats => by
      have next : bytes.take start ++
          [(bytes.take start).getD ((bytes.take start).length - distance) 0] =
            bytes.take (start + 1) := by
        have lengthTake : (bytes.take start).length = start := by
          simp only [List.length_take]; omega
        have copied : (bytes.take start).getD (start - distance) 0 = bytes.getD start 0 := by
          have := repeats 0 (by omega)
          simp only [Nat.add_zero] at this
          rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (by omega)]
        rw [lengthTake, copied, List.take_add_one, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      rw [copyBack, next, copyBack_take (start + 1) count (by omega) positive (by omega)
        (fun i below => by
          have := repeats (i + 1) (by omega)
          rwa [Nat.add_comm i 1, ← Nat.add_assoc] at this)]
      congr 1
      omega

theorem copyBack_match {input : List Int} {position distance length : Nat}
    (matched : MatchAt input position distance length) :
    copyBack ((virtualInput input).take (256 + position)) distance length =
      (virtualInput input).take (256 + position + length) := by
  obtain ⟨positive, near, -, -, inside, repeats⟩ := matched
  have inputLength : (virtualInput input).length = 256 + input.length := by
    simp only [virtualInput, initialWindow, List.length_append, List.length_replicate]
  exact copyBack_take _ _ (by omega) positive (by omega) repeats

/-- Each emitted symbol costs at most 9 bits per byte it appends to the history. -/
theorem symbolsBits_le_applyAll :
    ∀ (history : List Int) (symbols : List Symbol), EncSymbols symbols →
      9 * history.length + (symbolsBits symbols).length ≤ 9 * (applyAll history symbols).length
  | history, [], _ => by simp [symbolsBits, applyAll]
  | history, symbol :: symbols, emitted => by
    have hrest : EncSymbols symbols := fun s hs => emitted s (List.mem_cons_of_mem _ hs)
    have ih := symbolsBits_le_applyAll (symbol.apply history) symbols hrest
    have happly : applyAll history (symbol :: symbols) = applyAll (symbol.apply history) symbols :=
      rfl
    have hbits : (symbolsBits (symbol :: symbols)).length =
        symbol.bits.length + (symbolsBits symbols).length := by
      simp [symbolsBits]
    have hsym : 9 * history.length + symbol.bits.length ≤ 9 * (symbol.apply history).length := by
      obtain ⟨_, hlen⟩ := emitted symbol List.mem_cons_self
      cases symbol with
      | literal byte =>
        simp [Symbol.bits, Symbol.apply, natBits_length]
        omega
      | backref distance length =>
        have := hlen distance length rfl
        simp [Symbol.bits, Symbol.apply, natBits_length, copyBack_length]
        omega
    rw [happly, hbits]
    omega

theorem symbolsBits_bound {symbols : List Symbol} (emitted : EncSymbols symbols) :
    (symbolsBits symbols).length ≤ 9 * (expand symbols).length := by
  have h := symbolsBits_le_applyAll initialWindow symbols emitted
  rw [applyAll_initial, List.length_append] at h
  omega

end FmtSection
section DecFactsSection
open HS.Format LHL.Bench.Clib.Heatshrink.IntermediateSpecs.DecoderModel

/-- The number of bits of `current_byte` not read yet: `bit_index` is the next
one, 0 when none is left. -/
def decBitsLeft (bitIndex : Int) : Nat :=
  if bitIndex = 0 then 0 else Nat.log2 bitIndex.toNat + 1

/-- The bits of `current_byte` not read yet. -/
def decCurBits (d : Dec) : List Bool :=
  (byteBits d.currentByte).drop (8 - decBitsLeft d.bitIndex)

/-- The bytes of the input buffer not loaded yet. -/
def decUnread (d : Dec) : List Int :=
  (d.input.drop d.inputIndex.toNat).take (d.inputSize - d.inputIndex).toNat

/-- Every bit the decoder can still read, in order. -/
def decAvail (d : Dec) : List Bool := (decCurBits d) ++ streamBits (decUnread d)

/-- Bytes of the back-reference in progress still to push. -/
def decPendingOutput (d : Dec) : Int :=
  if d.state = Decoder.YIELD_BACKREF then d.outputCount else 0

/-- The state-dependent part of `DecInv`: the bits read are `symbols` then the
part of the symbol in progress, and `out` is their output. -/
def DecPhase (d : Dec) (symbols : List Symbol) (consumed : List Bool) (out : List Int) : Prop :=
  (d.state = Decoder.TAG_BIT ∧ consumed = symbolsBits symbols ∧ out = expand symbols) ∨
  (d.state = Decoder.YIELD_LITERAL ∧ consumed = symbolsBits symbols ++ [true] ∧
    out = expand symbols) ∨
  (d.state = Decoder.BACKREF_INDEX_LSB ∧ d.outputIndex = 0 ∧
    consumed = symbolsBits symbols ++ [false] ∧ out = expand symbols) ∨
  (d.state = Decoder.BACKREF_COUNT_LSB ∧ 1 ≤ d.outputIndex ∧ d.outputIndex ≤ 256 ∧
    d.outputCount = 0 ∧
    consumed = symbolsBits symbols ++ false :: natBits 8 (d.outputIndex.toNat - 1) ∧
    out = expand symbols) ∨
  (d.state = Decoder.YIELD_BACKREF ∧ ∃ length : Nat, 1 ≤ length ∧ length ≤ 16 ∧
    1 ≤ d.outputIndex ∧ d.outputIndex ≤ 256 ∧
    1 ≤ d.outputCount ∧ d.outputCount ≤ length ∧
    consumed = symbolsBits (symbols ++ [.backref d.outputIndex.toNat length]) ∧
    out = (copyBack (applyAll initialWindow symbols) d.outputIndex.toNat
      (length - d.outputCount.toNat)).drop 256)

/-- The window holds the last 256 bytes of the history (the initial zeros, then
`out`), the byte `back` positions back at `(head_index - back) mod 256`. -/
def WindowHolds (d : Dec) (out : List Int) : Prop :=
  d.headIndex = (out.length : Int) % 65536 ∧
    ∀ back : Nat, 1 ≤ back → back ≤ 256 →
      d.window.getD ((out.length + 256 - back) % 256) 0 =
        (initialWindow ++ out).getD (out.length + 256 - back) 0

/-- The decoder invariant: fed `sunk`, having pushed `out`, `d` is the `Format`
decoder stopped after the bits it read. -/
def DecInv (sunk out : List Int) (d : Dec) : Prop :=
  DecWf d ∧ ByteString sunk ∧ ByteString out ∧ WindowHolds d out ∧
    ∃ (read : List Int) (symbols : List Symbol) (consumed : List Bool),
      sunk = read ++ (decUnread d) ∧ streamBits read = consumed ++ (decCurBits d) ∧
      (∀ symbol ∈ symbols, symbol.Valid) ∧ DecPhase d symbols consumed out

/-- The decoder cannot advance without more input: the field its state reads
next is longer than the bits it has. -/
def DecStuck (d : Dec) : Prop :=
  (d.state = Decoder.TAG_BIT ∧ (decAvail d).length < 1) ∨
  (d.state = Decoder.YIELD_LITERAL ∧ (decAvail d).length < 8) ∨
  (d.state = Decoder.BACKREF_INDEX_LSB ∧ (decAvail d).length < 8) ∨
  (d.state = Decoder.BACKREF_COUNT_LSB ∧ (decAvail d).length < 4)

/-- `current_byte & bit_index`, `bit_index` a single bit: the bit of `current_byte`. -/
theorem and_two_pow_ne_zero_GetBitsSpec {c : Int} {s : Nat} (lower : 0 ≤ c) (upper : c < 256)
    (small : s < 8) :
    BV.binaryTotal 8 .and c (2 ^ s) ≠ 0 ↔ c.toNat.testBit s = true := by
  have value : BV.binaryTotal 8 .and c (2 ^ s) = Int.ofNat (c.toNat &&& 2 ^ s) := by
    rw [bvx_and]
    have cMod : c % 2 ^ 8 = c := Int.emod_eq_of_lt lower (by simpa using upper)
    have powLt : (2 : Nat) ^ s < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) small
    have powMod : (2 : Int) ^ s % 2 ^ 8 = ((2 ^ s : Nat) : Int) := by
      rw [show (2 : Int) ^ s = ((2 ^ s : Nat) : Int) by push_cast; rfl]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast powLt)
    rw [cMod, powMod, Int.toNat_natCast]
    rfl
  rw [value]
  constructor
  · intro nonzero
    cases bit : c.toNat.testBit s
    · exfalso
      apply nonzero
      have : c.toNat &&& 2 ^ s = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases same : s = i
        · subst same; simp [bit]
        · simp [same]
      rw [this]; rfl
    · rfl
  · intro bit zero
    have : (c.toNat &&& 2 ^ s).testBit s = true := by
      rw [Nat.testBit_and, Nat.testBit_two_pow_self, bit]; rfl
    have zero' : c.toNat &&& 2 ^ s = 0 := Int.ofNat.inj zero
    rw [zero', Nat.zero_testBit] at this
    exact Bool.false_ne_true this

theorem lshr_two_pow_GetBitsSpec {s : Nat} (small : s < 8) :
    BV.binaryTotal 8 .lshr (2 ^ s) 1 = if s = 0 then 0 else 2 ^ (s - 1) := by
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem shl_one_GetBitsSpec {count : Int} (lower : 1 ≤ count) (upper : count ≤ 8) :
    BV.binaryTotal 32 .shl 1 (count - 1) = 2 ^ (count - 1).toNat := by
  have : count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨ count = 5 ∨ count = 6 ∨ count = 7 ∨
    count = 8 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem shl_acc_GetBitsSpec {acc : Nat} (small : acc < 2 ^ 15) :
    BV.binaryTotal 16 .shl (acc : Int) 1 = ((2 * acc : Nat) : Int) := by
  rw [bvx_shl]
  have : ((1 : Int) % 2 ^ 16).toNat = 1 := by decide
  rw [this]
  push_cast
  omega

theorem or_one_GetBitsSpec {acc : Nat} (small : acc < 2 ^ 15) :
    BV.binaryTotal 16 .or ((2 * acc : Nat) : Int) 1 = ((2 * acc + 1 : Nat) : Int) := by
  rw [bvx_or]
  have mod : (((2 * acc : Nat) : Int) % 2 ^ 16).toNat = 2 * acc := by omega
  have one : ((1 : Int) % 2 ^ 16).toNat = 1 := by decide
  have orOne : 2 * acc ||| 1 = 2 * acc + 1 :=
    (Nat.two_pow_add_eq_or_of_lt (i := 1) (by decide) acc).symm
  rw [mod, one, orOne]

theorem add_one_GetBitsSpec {index : Int} (lower : 0 ≤ index) (upper : index < 32) :
    BV.binaryTotal 16 .add index 1 = index + 1 := by
  rw [bvx_add]
  omega

theorem norm_byte_GetBitsSpec {c : Int} (lower : 0 ≤ c) (upper : c < 256) : BV.norm 8 c = c := by
  rw [bvx_norm]
  omega

theorem byteBits_length_GetBitsSpec (byte : Int) : (byteBits byte).length = 8 := by
  simp [byteBits]

theorem byteBits_drop_GetBitsSpec (byte : Int) {s : Nat} (small : s < 8) :
    (byteBits byte).drop (8 - (s + 1)) = byte.toNat.testBit s :: (byteBits byte).drop (8 - s) := by
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem decBitsLeft_two_pow_GetBitsSpec (s : Nat) : decBitsLeft ((2 : Int) ^ s) = s + 1 := by
  have cast : (2 : Int) ^ s = ((2 ^ s : Nat) : Int) := by push_cast; rfl
  have positive : 0 < 2 ^ s := Nat.two_pow_pos s
  unfold decBitsLeft
  rw [cast, if_neg (by omega), Int.toNat_natCast, Nat.log2_two_pow]

theorem decBitsLeft_le_GetBitsSpec {bitIndex : Int} (wf : DecBitIndex bitIndex) :
    decBitsLeft bitIndex ≤ 8 := by
  rcases wf with zero | ⟨s, small, rfl⟩
  · simp [zero, decBitsLeft]
  · rw [decBitsLeft_two_pow_GetBitsSpec]; omega

theorem curBits_length_GetBitsSpec {d : Dec} (wf : DecBitIndex d.bitIndex) :
    (decCurBits d).length = decBitsLeft d.bitIndex := by
  have := decBitsLeft_le_GetBitsSpec wf
  simp [decCurBits, byteBits_length_GetBitsSpec]
  omega

theorem unread_length_GetBitsSpec {d : Dec} (wf : DecWf d) :
    (decUnread d).length = (d.inputSize - d.inputIndex).toNat := by
  obtain ⟨inputLength, -, -, -, sizeLower, sizeUpper, sizeZero, sizeNonzero, -⟩ := wf
  simp only [decUnread, List.length_take, List.length_drop, inputLength]
  by_cases zero : d.inputSize = 0
  · have := sizeZero zero; omega
  · have := sizeNonzero zero; omega

theorem streamBits_length_GetBitsSpec (bytes : List Int) :
    (streamBits bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
      simp only [streamBits, List.flatMap_cons, List.length_append, byteBits_length_GetBitsSpec] at ih ⊢
      simp only [List.length_cons]
      omega

theorem streamBits_append_GetBitsSpec (left right : List Int) :
    streamBits (left ++ right) = streamBits left ++ streamBits right := by
  simp [streamBits, List.flatMap_append]

theorem bitsValue_append_bit_GetBitsSpec (bits : List Bool) (bit : Bool) :
    bitsValue (bits ++ [bit]) = 2 * bitsValue bits + if bit then 1 else 0 := by
  simp [bitsValue, List.foldl_append]

theorem foldl_bits_lt_GetBitsSpec (bits : List Bool) (acc : Nat) :
    bits.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) acc <
      (acc + 1) * 2 ^ bits.length := by
  induction bits generalizing acc with
  | nil => simp
  | cons bit rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      refine Nat.lt_of_lt_of_le (ih _) ?_
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2, ← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      split <;> omega

theorem bitsValue_lt_GetBitsSpec (bits : List Bool) : bitsValue bits < 2 ^ bits.length := by
  have := foldl_bits_lt_GetBitsSpec bits 0
  simpa [bitsValue] using this

/-- Loading the next input byte moves it from the unread bytes to `current_byte`, whole. -/
theorem loadByte_spec_GetBitsSpec {d : Dec} (wf : DecWf d) (nonempty : d.inputSize ≠ 0) :
    (∃ loaded : List Int, (decUnread d) = loaded ++ (decUnread (loadByte d)) ∧
      streamBits loaded = (decCurBits (loadByte d))) ∧
    (loadByte d).bitIndex = 2 ^ 7 ∧ DecWf (loadByte d) ∧
    (loadByte d).state = d.state ∧ (loadByte d).outputIndex = d.outputIndex ∧
    (loadByte d).outputCount = d.outputCount ∧ (loadByte d).headIndex = d.headIndex ∧
    (loadByte d).window = d.window := by
  obtain ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLower, sizeUpper, sizeZero,
    sizeNonzero, byteLower, byteUpper, bitIndexWf, rest⟩ := wf
  obtain ⟨indexLower, indexUpper⟩ := sizeNonzero nonempty
  have inBounds : d.inputIndex.toNat < d.input.length := by omega
  have byteRange := inputBytes _ (List.getElem_mem inBounds)
  have unreadCons : (decUnread d) = d.input[d.inputIndex.toNat] ::
      (d.input.drop (d.inputIndex.toNat + 1)).take (d.inputSize - (d.inputIndex + 1)).toNat := by
    simp only [decUnread]
    rw [List.drop_eq_getElem_cons inBounds,
      show (d.inputSize - d.inputIndex).toNat = (d.inputSize - (d.inputIndex + 1)).toNat + 1 by omega,
      List.take_succ_cons]
  have curBitsLoaded : ∀ e : Dec, e.currentByte = d.input[d.inputIndex.toNat] → e.bitIndex = 128 →
      (decCurBits e) = streamBits [d.input[d.inputIndex.toNat]] := by
    intro e byte bitIndex
    simp only [decCurBits, byte, bitIndex, show (128 : Int) = 2 ^ 7 by rfl, decBitsLeft_two_pow_GetBitsSpec,
      streamBits, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  have byteEq : BV.norm 8 (d.input.getD d.inputIndex.toNat 0) = d.input[d.inputIndex.toNat] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inBounds, Option.getD_some,
      norm_byte_GetBitsSpec byteRange.1 byteRange.2]
  dsimp only [loadByte]
  rw [byteEq, add_one_GetBitsSpec indexLower (by omega)]
  by_cases last : d.inputIndex + 1 = d.inputSize
  · rw [if_pos last]
    dsimp only
    refine ⟨⟨[d.input[d.inputIndex.toNat]], ?_, (curBitsLoaded _ rfl rfl).symm⟩, rfl, ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    · rw [unreadCons, show (d.inputSize - (d.inputIndex + 1)).toNat = 0 by omega]
      simp [decUnread]
    · exact ⟨inputLength, windowLength, inputBytes, windowBytes, Int.le_refl _, (by decide : (0 : Int) ≤ 32),
        fun _ => rfl, fun h => absurd rfl h, byteRange.1, byteRange.2, Or.inr ⟨7, by decide, rfl⟩,
        rest⟩
  · rw [if_neg last]
    dsimp only
    refine ⟨⟨[d.input[d.inputIndex.toNat]], ?_, (curBitsLoaded _ rfl rfl).symm⟩, rfl, ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    · rw [unreadCons]
      simp only [decUnread, List.cons_append, List.nil_append,
        show (d.inputIndex + 1).toNat = d.inputIndex.toNat + 1 by omega]
    · exact ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLower, sizeUpper,
        fun h => absurd h nonempty, fun _ =>
          ⟨(by omega : 0 ≤ d.inputIndex + 1), (by omega : d.inputIndex + 1 < d.inputSize)⟩, byteRange.1, byteRange.2,
        Or.inr ⟨7, by decide, rfl⟩, rest⟩

/-- Reading the bit at `bit_index` takes the first bit left in `current_byte`. -/
theorem shift_spec_GetBitsSpec {d : Dec} (wf : DecWf d) {s : Nat} (small : s < 8)
    (bit : d.bitIndex = 2 ^ s) :
    (decCurBits d) = decide (BV.binaryTotal 8 .and d.currentByte d.bitIndex ≠ 0) ::
        (decCurBits { d with bitIndex := BV.binaryTotal 8 .lshr d.bitIndex 1 }) ∧
      DecWf { d with bitIndex := BV.binaryTotal 8 .lshr d.bitIndex 1 } := by
  obtain ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLower, sizeUpper, sizeZero,
    sizeNonzero, byteLower, byteUpper, -, rest⟩ := wf
  have shifted : decBitsLeft (BV.binaryTotal 8 .lshr d.bitIndex 1) = s ∧
      DecBitIndex (BV.binaryTotal 8 .lshr d.bitIndex 1) := by
    rw [bit, lshr_two_pow_GetBitsSpec small]
    by_cases zero : s = 0
    · rw [if_pos zero, zero]
      exact ⟨by simp [decBitsLeft], Or.inl rfl⟩
    · rw [if_neg zero, decBitsLeft_two_pow_GetBitsSpec]
      exact ⟨by omega, Or.inr ⟨s - 1, by omega, rfl⟩⟩
  refine ⟨?_, inputLength, windowLength, inputBytes, windowBytes, sizeLower, sizeUpper, sizeZero,
    sizeNonzero, byteLower, byteUpper, shifted.2, rest⟩
  simp only [decCurBits]
  rw [shifted.1, bit, decBitsLeft_two_pow_GetBitsSpec, byteBits_drop_GetBitsSpec _ small]
  simp [and_two_pow_ne_zero_GetBitsSpec byteLower byteUpper small]

/-- The decoder a pass of the loop reads its bit from: the next input byte loaded when
`current_byte` is used up. -/
def refill_GetBitsSpec (d : Dec) : Dec := if d.bitIndex = 0 then loadByte d else d

/-- The decoder after a pass of the loop. -/
def passDec_GetBitsSpec (d : Dec) : Dec :=
  { refill_GetBitsSpec d with bitIndex := BV.binaryTotal 8 .lshr (refill_GetBitsSpec d).bitIndex 1 }

/-- The bit a pass of the loop reads. -/
def passBit_GetBitsSpec (d : Dec) : Bool :=
  decide (BV.binaryTotal 8 .and (refill_GetBitsSpec d).currentByte (refill_GetBitsSpec d).bitIndex ≠ 0)

theorem pass_spec_GetBitsSpec {d : Dec} (wf : DecWf d) (nonempty : (decAvail d) ≠ []) :
    ¬(d.bitIndex = 0 ∧ d.inputSize = 0) ∧
      (∃ loaded : List Int, (decUnread d) = loaded ++ (decUnread (passDec_GetBitsSpec d)) ∧
        (decCurBits d) ++ streamBits loaded = passBit_GetBitsSpec d :: (decCurBits (passDec_GetBitsSpec d))) ∧
      (passDec_GetBitsSpec d).state = d.state ∧ (passDec_GetBitsSpec d).outputIndex = d.outputIndex ∧
      (passDec_GetBitsSpec d).outputCount = d.outputCount ∧ (passDec_GetBitsSpec d).headIndex = d.headIndex ∧
      (passDec_GetBitsSpec d).window = d.window ∧ DecWf (passDec_GetBitsSpec d) := by
  have bitIndexWf : DecBitIndex d.bitIndex := wf.2.2.2.2.2.2.2.2.2.2.1
  have notStuck : ¬(d.bitIndex = 0 ∧ d.inputSize = 0) := by
    intro ⟨zero, empty⟩
    apply nonempty
    have curLength := curBits_length_GetBitsSpec bitIndexWf
    have unreadLength := unread_length_GetBitsSpec wf
    have index := wf.2.2.2.2.2.2.1 empty
    rw [zero, show decBitsLeft 0 = 0 by simp [decBitsLeft]] at curLength
    rw [empty, index] at unreadLength
    rw [← List.length_eq_zero_iff, decAvail, List.length_append, streamBits_length_GetBitsSpec,
      curLength, unreadLength]
    rfl
  refine ⟨notStuck, ?_⟩
  by_cases zero : d.bitIndex = 0
  · have refilled : refill_GetBitsSpec d = loadByte d := by simp [refill_GetBitsSpec, zero]
    obtain ⟨⟨loaded, unread, bits⟩, loadedBit, loadedWf, sameState, sameOutputIndex,
      sameOutputCount, sameHead, sameWindow⟩ := loadByte_spec_GetBitsSpec wf (fun empty => notStuck ⟨zero, empty⟩)
    obtain ⟨split, shiftedWf⟩ := shift_spec_GetBitsSpec loadedWf (by decide) loadedBit
    have noBits : (decCurBits d) = [] := by
      rw [← List.length_eq_zero_iff, curBits_length_GetBitsSpec bitIndexWf, zero]
      simp [decBitsLeft]
    unfold passDec_GetBitsSpec passBit_GetBitsSpec
    rw [refilled]
    exact ⟨⟨loaded, unread, by rw [noBits, List.nil_append, bits, split]⟩, sameState,
      sameOutputIndex, sameOutputCount, sameHead, sameWindow, shiftedWf⟩
  · have refilled : refill_GetBitsSpec d = d := by simp [refill_GetBitsSpec, zero]
    obtain ⟨s, small, bit⟩ := bitIndexWf.resolve_left zero
    obtain ⟨split, shiftedWf⟩ := shift_spec_GetBitsSpec wf small bit
    unfold passDec_GetBitsSpec passBit_GetBitsSpec
    rw [refilled]
    exact ⟨⟨[], rfl, by rw [split]; simp [streamBits]⟩, rfl, rfl, rfl, rfl, rfl, shiftedWf⟩

/-- `step` is `d` after reading the next `n` bits after `pre`: the loop's conclusion. -/
def Reads_GetBitsSpec (n : Nat) (pre : List Bool) (d : Dec) (step : Int × Dec) : Prop :=
  step.1 = bitsValue (pre ++ (decAvail d).take n) ∧
    (∃ loaded : List Int, (decUnread d) = loaded ++ (decUnread step.2) ∧
      (decCurBits d) ++ streamBits loaded = (decAvail d).take n ++ (decCurBits step.2)) ∧
    step.2.state = d.state ∧ step.2.outputIndex = d.outputIndex ∧
    step.2.outputCount = d.outputCount ∧ step.2.headIndex = d.headIndex ∧
    step.2.window = d.window ∧ DecWf step.2

theorem getBitsLoop_reads_GetBitsSpec (n : Nat) : ∀ (pre : List Bool) (d : Dec), DecWf d →
    n ≤ (decAvail d).length → pre.length + n ≤ 16 →
    Reads_GetBitsSpec n pre d (getBitsLoop n (bitsValue pre) d) := by
  induction n with
  | zero =>
      intro pre d wf _ _
      exact ⟨by simp [getBitsLoop], ⟨[], by simp [getBitsLoop], by simp [getBitsLoop, streamBits]⟩,
        rfl, rfl, rfl, rfl, rfl, wf⟩
  | succ n ih =>
      intro pre d wf enough room
      have nonempty : (decAvail d) ≠ [] := by
        intro empty
        rw [empty] at enough
        simp at enough
      obtain ⟨notStuck, ⟨loaded, unread, bits⟩, sameState, sameOutputIndex, sameOutputCount,
        sameHead, sameWindow, passWf⟩ := pass_spec_GetBitsSpec wf nonempty
      have availSplit : (decAvail d) = passBit_GetBitsSpec d :: (decAvail (passDec_GetBitsSpec d)) := by
        simp only [decAvail]
        rw [unread, streamBits_append_GetBitsSpec, ← List.append_assoc, bits]
        rfl
      have small : bitsValue pre < 2 ^ 15 :=
        Nat.lt_of_lt_of_le (bitsValue_lt_GetBitsSpec pre) (Nat.pow_le_pow_right (by decide) (by omega))
      have unfolded : getBitsLoop (n + 1) (bitsValue pre) d =
          getBitsLoop n (bitsValue (pre ++ [passBit_GetBitsSpec d])) (passDec_GetBitsSpec d) := by
        rw [getBitsLoop, if_neg notStuck, bitsValue_append_bit_GetBitsSpec, passDec_GetBitsSpec]
        unfold passBit_GetBitsSpec refill_GetBitsSpec
        dsimp only
        rw [shl_acc_GetBitsSpec small]
        by_cases bit : BV.binaryTotal 8 .and (if d.bitIndex = 0 then loadByte d else d).currentByte
            (if d.bitIndex = 0 then loadByte d else d).bitIndex ≠ 0
        · rw [if_pos bit, or_one_GetBitsSpec small, decide_eq_true bit]
          rfl
        · rw [if_neg bit, decide_eq_false bit]
          rfl
      rw [availSplit] at enough
      obtain ⟨value, ⟨loadedRest, unreadRest, bitsRest⟩, restState, restOutputIndex,
        restOutputCount, restHead, restWindow, restWf⟩ :=
        ih (pre ++ [passBit_GetBitsSpec d]) (passDec_GetBitsSpec d) passWf
          (by simp only [List.length_cons] at enough; omega)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [unfolded]
      refine ⟨?_, ⟨loaded ++ loadedRest, ?_, ?_⟩, restState.trans sameState,
        restOutputIndex.trans sameOutputIndex, restOutputCount.trans sameOutputCount,
        restHead.trans sameHead, restWindow.trans sameWindow, restWf⟩
      · rw [value, availSplit, List.take_succ_cons, List.append_assoc]
        rfl
      · rw [unread, unreadRest, List.append_assoc]
      · rw [streamBits_append_GetBitsSpec, ← List.append_assoc, bits, availSplit, List.take_succ_cons,
          List.cons_append, List.cons_append, bitsRest]

/-- The test `get_bits` makes before its loop fails exactly when fewer bits are available
than asked. -/
theorem stuck_iff_GetBitsSpec {d : Dec} {count : Int} (wf : DecWf d) (lower : 1 ≤ count)
    (upper : count ≤ 8) :
    (d.inputSize = 0 ∧ d.bitIndex < BV.binaryTotal 32 .shl 1 (count - 1)) ↔
      (decAvail d).length < count.toNat := by
  have bitIndexWf : DecBitIndex d.bitIndex := wf.2.2.2.2.2.2.2.2.2.2.1
  have availLength : (decAvail d).length =
      decBitsLeft d.bitIndex + 8 * (d.inputSize - d.inputIndex).toNat := by
    rw [decAvail, List.length_append, curBits_length_GetBitsSpec bitIndexWf, streamBits_length_GetBitsSpec,
      unread_length_GetBitsSpec wf]
  rw [shl_one_GetBitsSpec lower upper, availLength]
  by_cases empty : d.inputSize = 0
  · rw [empty, wf.2.2.2.2.2.2.1 empty]
    simp only [true_and, Int.sub_self, Int.toNat_zero, Nat.mul_zero, Nat.add_zero]
    have powCast : (2 : Int) ^ (count - 1).toNat = ((2 ^ (count - 1).toNat : Nat) : Int) := by
      push_cast; rfl
    rcases bitIndexWf with zero | ⟨s, small, bit⟩
    · rw [zero, powCast, show decBitsLeft 0 = 0 by simp [decBitsLeft]]
      have := Nat.two_pow_pos (count - 1).toNat
      constructor <;> intro <;> omega
    · rw [bit, decBitsLeft_two_pow_GetBitsSpec, powCast,
        show (2 : Int) ^ s = ((2 ^ s : Nat) : Int) by push_cast; rfl, Int.ofNat_lt,
        Nat.pow_lt_pow_iff_right (by decide)]
      omega
  · have := wf.2.2.2.2.2.2.2.1 empty
    constructor
    · intro stuck; exact absurd stuck.1 empty
    · intro short; omega

theorem getBits_spec {d : Dec} {count : Int} (wf : DecWf d) (countRange : 1 ≤ count ∧ count ≤ 8) :
    let step := getBits d count
    ((decAvail d).length < count.toNat → step.1 = NO_BITS ∧ step.2 = d) ∧
      (count.toNat ≤ (decAvail d).length →
        step.1 = bitsValue ((decAvail d).take count.toNat) ∧
          (decAvail step.2) = (decAvail d).drop count.toNat ∧
          (∃ loaded : List Int, (decUnread d) = loaded ++ (decUnread step.2) ∧
            (decCurBits d) ++ streamBits loaded = (decAvail d).take count.toNat ++ (decCurBits step.2)) ∧
          step.2.state = d.state ∧ step.2.outputIndex = d.outputIndex ∧
          step.2.outputCount = d.outputCount ∧ step.2.headIndex = d.headIndex ∧
          step.2.window = d.window ∧ DecWf step.2) := by
  obtain ⟨lower, upper⟩ := countRange
  have narrow : ¬15 < count := by omega
  have stuck := stuck_iff_GetBitsSpec wf lower upper
  dsimp only
  constructor
  · intro short
    rw [getBits, if_neg narrow, if_pos (stuck.mpr short)]
    exact ⟨rfl, rfl⟩
  · intro enough
    have loop : getBits d count = getBitsLoop count.toNat (bitsValue []) d := by
      rw [getBits, if_neg narrow, if_neg (fun short => Nat.not_lt.mpr enough (stuck.mp short))]
      rfl
    obtain ⟨value, ⟨loaded, unread, bits⟩, sameState, sameOutputIndex, sameOutputCount, sameHead,
      sameWindow, stepWf⟩ := getBitsLoop_reads_GetBitsSpec count.toNat [] d wf enough (by simp; omega)
    rw [loop]
    have availSplit : (decAvail d) = (decAvail d).take count.toNat ++
        (decAvail (getBitsLoop count.toNat (bitsValue []) d).2) := by
      conv => lhs; rw [decAvail, unread, streamBits_append_GetBitsSpec, ← List.append_assoc, bits,
        List.append_assoc]
      rfl
    refine ⟨by simpa using value, ?_, ⟨loaded, unread, bits⟩, sameState, sameOutputIndex,
      sameOutputCount, sameHead, sameWindow, stepWf⟩
    calc (decAvail (getBitsLoop count.toNat (bitsValue []) d).2)
        = ((decAvail d).take count.toNat ++
            (decAvail (getBitsLoop count.toNat (bitsValue []) d).2)).drop count.toNat :=
          (List.drop_left' (by simp; omega)).symm
      _ = (decAvail d).drop count.toNat := by rw [← availSplit]

theorem foldl_bitsValue_lt_DecInvCountLsb (bits : List Bool) (acc k : Nat) (fits : acc < 2 ^ k) :
    bits.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) acc < 2 ^ (k + bits.length) := by
  induction bits generalizing acc k with
  | nil => simpa using fits
  | cons bit rest ih =>
    have step := ih (2 * acc + if bit then 1 else 0) (k + 1) (by rw [Nat.pow_succ]; split <;> omega)
    simpa [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using step

theorem bitsValue_lt_DecInvCountLsb (bits : List Bool) : bitsValue bits < 2 ^ bits.length := by
  simpa [bitsValue] using foldl_bitsValue_lt_DecInvCountLsb bits 0 0 (by decide)

/-- `output_count` after the field: `(0 | bits) + 1` in 16 bits. -/
theorem count_of_bits_DecInvCountLsb : ∀ bits : Nat, bits < 16 →
    BV.binaryTotal 16 .add (BV.binaryTotal 16 .or 0 bits) 1 = (bits : Int) + 1 := by
  decide

theorem decInv_countLsb {sunk out bytes : List Int} {d d1 : Dec} {count bufSize next : Int}
    (inv : DecInv sunk out d) (state : d.state = Decoder.BACKREF_COUNT_LSB)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) (bufFits : FitsSize bufSize)
    (step : decStep d count bufSize = some (next, d1, bytes)) :
    DecInv sunk (out ++ bytes) { d1 with state := BV.norm 8 next } ∧
      (BV.norm 8 next = d.state → DecStuck d ∧ d1 = d ∧ bytes = []) := by
  obtain ⟨wf, sunkBytes, outBytes, window, read, symbols, consumed, sunkEq, readBits, valid,
    phase⟩ := id inv
  simp only [decStep, state, Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
    Decoder.BACKREF_COUNT_LSB] at step
  obtain ⟨rfl, rfl, rfl⟩ := step
  obtain ⟨-, index₁, index₂, count₀, consumedEq, outEq⟩ :
      d.state = Decoder.BACKREF_COUNT_LSB ∧ 1 ≤ d.outputIndex ∧ d.outputIndex ≤ 256 ∧
        d.outputCount = 0 ∧
        consumed = symbolsBits symbols ++ false :: natBits 8 (d.outputIndex.toNat - 1) ∧
        out = expand symbols := by
    rcases phase with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | h | ⟨h, -⟩ <;>
      first | exact h | (rw [state] at h; exact absurd h (by decide))
  have spec := getBits_spec (count := 4) wf ⟨by decide, by decide⟩
  simp only at spec
  by_cases short : (decAvail d).length < 4
  · obtain ⟨noBits, same⟩ := spec.1 short
    have bits : getBits d 4 = (NO_BITS, d) := Prod.ext noBits same
    have norm : BV.norm 8 Decoder.BACKREF_COUNT_LSB = d.state := by rw [state]; decide
    simp only [stBackrefCountLsb, bits, ↓reduceIte, norm, List.append_nil]
    exact ⟨inv, fun _ => ⟨Or.inr (Or.inr (Or.inr ⟨state, short⟩)), trivial, trivial⟩⟩
  · rcases got : getBits d 4 with ⟨bits, d'⟩
    rw [got] at spec
    obtain ⟨value, -, ⟨loaded, unreadEq, loadedBits⟩, state', index', count', head', window',
      wf'⟩ := spec.2 (by omega)
    simp only [show Int.toNat 4 = 4 from rfl] at value loadedBits
    simp only at unreadEq state' index' count' head' window' wf'
    generalize fieldEq : bitsValue ((decAvail d).take 4) = field at value
    subst value
    have takeLength : ((decAvail d).take 4).length = 4 := by simp; omega
    have small : field < 16 := by
      have := bitsValue_lt_DecInvCountLsb ((decAvail d).take 4); rw [takeLength, fieldEq] at this; omega
    have notNoBits : (field : Int) ≠ NO_BITS := by rw [NO_BITS]; omega
    have norm : BV.norm 8 Decoder.YIELD_BACKREF = Decoder.YIELD_BACKREF := by decide
    simp only [stBackrefCountLsb, got, notNoBits, ↓reduceIte, norm, count', count₀,
      count_of_bits_DecInvCountLsb field small, List.append_nil]
    refine ⟨⟨?_, sunkBytes, outBytes, ?_, read ++ loaded, symbols,
      consumed ++ natBits 4 field, ?_, ?_, valid, ?_⟩, ?_⟩
    · obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, w₁₁, w₁₂, w₁₃, w₁₄, w₁₅, -, -, -⟩ := wf'
      exact ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, w₁₁, w₁₂, w₁₃, w₁₄, w₁₅, by simp only; omega,
        by simp only; omega,
        Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    · simpa [WindowHolds, head', window'] using window
    · rw [sunkEq, unreadEq, List.append_assoc]; rfl
    · show streamBits (read ++ loaded) = consumed ++ natBits 4 field ++ (decCurBits d')
      rw [streamBits, List.flatMap_append, ← streamBits, ← streamBits, readBits,
        List.append_assoc, loadedBits, ← fieldEq, natBits_bitsValue takeLength, List.append_assoc]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, field + 1, by omega, by omega, ?_⟩)))
      refine ⟨by simp only [index']; omega, by simp only [index']; omega, by simp only; omega,
        by simp only; omega, ?_, ?_⟩
      · simp [symbolsBits, List.flatMap_append, Symbol.bits, consumedEq, index']
      · simp [outEq, expand, copyBack, index']
    · intro h
      rw [state] at h
      exact absurd h (by decide)

theorem decInv_final {stream out : List Int} {d : Dec}
    (inv : DecInv stream out d) (stuck : DecStuck d) : (decode stream).1 = out := by
  obtain ⟨-, -, -, -, read, symbols, consumed, hsunk, hread, valid, phase⟩ := inv
  have hbits : streamBits stream = consumed ++ (decAvail d) := by
    rw [hsunk, streamBits, List.flatMap_append, ← streamBits, ← streamBits, hread, decAvail,
      List.append_assoc]
  -- After the symbols, the format decoder stops on `tail`, too short for a symbol.
  have finish : ∀ tail, consumed ++ (decAvail d) = symbolsBits symbols ++ tail →
      (∀ rest, tail = true :: rest → rest.length < 8) →
      (∀ rest, tail = false :: rest → rest.length < 12) → out = expand symbols →
      (decode stream).1 = out := by
    intro tail htail shortLiteral shortBackref hout
    rw [decode, hbits, htail, decodeFrom_symbols valid,
      decodeFrom_short _ shortLiteral shortBackref, hout, expand]
  rcases phase with ⟨hs, hc, hout⟩ | ⟨hs, hc, hout⟩ | ⟨hs, -, hc, hout⟩ |
      ⟨hs, -, -, -, hc, hout⟩ | ⟨hs, -⟩ <;>
    rcases stuck with ⟨hs', hlen⟩ | ⟨hs', hlen⟩ | ⟨hs', hlen⟩ | ⟨hs', hlen⟩ <;>
    rw [hs] at hs' <;> simp only [Decoder.TAG_BIT, Decoder.YIELD_LITERAL,
      Decoder.BACKREF_INDEX_LSB, Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF] at hs' <;>
    try contradiction
  · have havail : (decAvail d) = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine finish [] (by simp [hc, havail]) (by simp) (by simp) hout
  · refine finish (true :: (decAvail d)) (by simp [hc]) (fun rest h => ?_) (by simp) hout
    cases h; exact hlen
  · refine finish (false :: (decAvail d)) (by simp [hc]) (by simp) (fun rest h => ?_) hout
    cases h; omega
  · refine finish (false :: (natBits 8 (d.outputIndex.toNat - 1) ++ (decAvail d))) (by simp [hc])
      (by simp) (fun rest h => ?_) hout
    cases h; simp [natBits_length]; omega

/-- A bit list read as a number is below `2 ^ length`, from any accumulator. -/
theorem foldl_bitsValue_lt_DecInvIndexLsb (bits : List Bool) (acc : Nat) :
    bits.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) acc < (acc + 1) * 2 ^ bits.length := by
  induction bits generalizing acc with
  | nil => simp
  | cons bit rest ih =>
      have step : 2 * acc + (if bit then 1 else 0) + 1 ≤ (acc + 1) * 2 := by
        cases bit <;> simp <;> omega
      refine Nat.lt_of_lt_of_le (ih _) ?_
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ step

theorem bitsValue_lt_DecInvIndexLsb (bits : List Bool) : bitsValue bits < 2 ^ bits.length := by
  have bound := foldl_bitsValue_lt_DecInvIndexLsb bits 0
  rw [Nat.zero_add, Nat.one_mul] at bound
  exact bound

/-- `st_backref_index_lsb`'s new `output_index`, from 0 and a byte read. -/
theorem index_of_byte_DecInvIndexLsb {value : Nat} (fits : value < 256) :
    BV.binaryTotal 16 .add (BV.binaryTotal 16 .or 0 (value : Int)) 1 = (value : Int) + 1 := by
  have ored : BV.binaryTotal 16 .or 0 (value : Int) = (value : Int) := by
    rw [bvx_or]
    have : ((value : Int) % 2 ^ 16).toNat = value := by omega
    rw [this]
    simp
  rw [ored, bvx_add]
  omega

theorem decInv_indexLsb {sunk out bytes : List Int} {d d1 : Dec} {count bufSize next : Int}
    (inv : DecInv sunk out d) (state : d.state = Decoder.BACKREF_INDEX_LSB)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) (bufFits : FitsSize bufSize)
    (step : decStep d count bufSize = some (next, d1, bytes)) :
    DecInv sunk (out ++ bytes) { d1 with state := BV.norm 8 next } ∧
      (BV.norm 8 next = d.state → DecStuck d ∧ d1 = d ∧ bytes = []) := by
  obtain ⟨wf, sunkBytes, outBytes, window, read, symbols, consumed, sunkEq, streamEq, valid,
    phase⟩ := inv
  have indexZero : d.outputIndex = 0 ∧ consumed = symbolsBits symbols ++ [false] ∧
      out = expand symbols := by
    rcases phase with ⟨s, -⟩ | ⟨s, -⟩ | ⟨-, zero, eq, outEq⟩ | ⟨s, -⟩ | ⟨s, -⟩
    all_goals first
      | exact ⟨zero, eq, outEq⟩
      | (rw [state] at s; simp [Decoder.BACKREF_INDEX_LSB, Decoder.TAG_BIT, Decoder.YIELD_LITERAL,
          Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF] at s)
  obtain ⟨zero, consumedEq, outEq⟩ := indexZero
  simp only [decStep, state, Decoder.BACKREF_INDEX_LSB, Decoder.TAG_BIT, Decoder.YIELD_LITERAL,
    if_neg (by decide : (3 : Int) ≠ 0), if_neg (by decide : (3 : Int) ≠ 1), if_true,
    Option.some.injEq, Prod.mk.injEq] at step
  obtain ⟨nextEq, d1Eq, bytesEq⟩ := step
  subst bytesEq
  have spec := getBits_spec (count := 8) wf (by decide)
  simp only [show (8 : Int).toNat = 8 by rfl] at spec
  by_cases short : (decAvail d).length < 8
  · obtain ⟨noBits, same⟩ := spec.1 short
    have nextIs : next = Decoder.BACKREF_INDEX_LSB := by
      rw [← nextEq, stBackrefIndexLsb]; simp [noBits]
    have d1Is : d1 = d := by
      rw [← d1Eq, stBackrefIndexLsb]; simp [noBits, same]
    have normed : BV.norm 8 next = d.state := by
      rw [nextIs, state]; decide
    subst d1Is
    rw [normed]
    refine ⟨⟨wf, sunkBytes, by simpa using outBytes, by simpa using window, read, symbols,
      consumed, sunkEq, streamEq, valid, ?_⟩, fun _ => ⟨Or.inr (Or.inr (Or.inl ⟨state, short⟩)),
      rfl, rfl⟩⟩
    simpa using phase
  · have long : 8 ≤ (decAvail d).length := by omega
    obtain ⟨value, availAfter, ⟨loaded, unreadEq, bitsEq⟩, stateAfter, indexAfter, countAfter,
      headAfter, windowAfter, wfAfter⟩ := spec.2 long
    have fits : bitsValue ((decAvail d).take 8) < 256 := by
      have bound := bitsValue_lt_DecInvIndexLsb ((decAvail d).take 8)
      rwa [List.length_take, Nat.min_eq_left long] at bound
    have notNoBits : (getBits d 8).1 ≠ NO_BITS := by
      rw [value, NO_BITS]; omega
    have indexIs : BV.binaryTotal 16 .add (BV.binaryTotal 16 .or (getBits d 8).2.outputIndex
        (getBits d 8).1) 1 = (bitsValue ((decAvail d).take 8) : Int) + 1 := by
      rw [indexAfter, zero, value]; exact index_of_byte_DecInvIndexLsb fits
    have nextIs : next = Decoder.BACKREF_COUNT_LSB := by
      rw [← nextEq, stBackrefIndexLsb]; simp [notNoBits]
    have d1Is : d1 = { (getBits d 8).2 with
        outputIndex := (bitsValue ((decAvail d).take 8) : Int) + 1, outputCount := 0 } := by
      rw [← d1Eq, stBackrefIndexLsb]; simp [notNoBits, indexIs]
    have normed : BV.norm 8 next = Decoder.BACKREF_COUNT_LSB := by
      rw [nextIs]; decide
    subst d1Is
    rw [normed]
    refine ⟨?_, fun same => by rw [state] at same; simp [Decoder.BACKREF_COUNT_LSB,
      Decoder.BACKREF_INDEX_LSB] at same⟩
    obtain ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh, emptyIndex,
      indexRange, byteLow, byteHigh, bitIndex, headLow, headHigh, -, -, -, -, -⟩ := wfAfter
    refine ⟨⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh, emptyIndex,
      indexRange, byteLow, byteHigh, bitIndex, headLow, headHigh,
      (by show (0 : Int) ≤ (bitsValue ((decAvail d).take 8) : Int) + 1; omega),
      (by show (bitsValue ((decAvail d).take 8) : Int) + 1 < 65536; omega),
      Int.le_refl 0, (by show (0 : Int) < 65536; omega), Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, sunkBytes,
      by simpa using outBytes, ?_, read ++ loaded, symbols,
      symbolsBits symbols ++ false :: natBits 8 (bitsValue ((decAvail d).take 8)), ?_, ?_, valid, ?_⟩
    · simpa [WindowHolds, headAfter, windowAfter] using window
    · rw [sunkEq, unreadEq, List.append_assoc]; rfl
    · rw [natBits_bitsValue (by rw [List.length_take, Nat.min_eq_left long])]
      simp only [streamBits, List.flatMap_append] at streamEq bitsEq ⊢
      rw [streamEq, consumedEq, List.append_assoc, bitsEq]
      simp [decCurBits]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
        (by show (1 : Int) ≤ (bitsValue ((decAvail d).take 8) : Int) + 1; omega),
        (by show (bitsValue ((decAvail d).take 8) : Int) + 1 ≤ 256; omega), rfl, ?_,
        by simpa using outEq⟩)))
      show _ = symbolsBits symbols ++
        false :: natBits 8 (((bitsValue ((decAvail d).take 8) : Int) + 1).toNat - 1)
      congr 3

/-- Bits that start with whole symbols decode to at least what those symbols
produce. -/
theorem applyAll_length_le_DecInvPrefix {symbols : List Symbol}
    (valid : ∀ symbol ∈ symbols, symbol.Valid) (rest : List Bool) :
    (applyAll initialWindow symbols).length ≤
      (decodeFrom (symbolsBits symbols ++ rest) initialWindow).1.length := by
  rw [decodeFrom_symbols valid]
  obtain ⟨suffix, h⟩ := decodeFrom_grows rest (applyAll initialWindow symbols)
  rw [h, List.length_append]
  omega

theorem decInv_prefix {sunk out stream input : List Int} {d : Dec}
    (inv : DecInv sunk out d) (fed : sunk <+: stream) (decodes : Decodes stream input) :
    (out.length : Int) + (decPendingOutput d) ≤ input.length := by
  obtain ⟨_, _, _, _, read, symbols, consumed, hsunk, hread, valid, phase⟩ := inv
  obtain ⟨tail, rfl⟩ := fed
  obtain ⟨_, hdecode, _, _⟩ := decodes
  -- The stream's bits are the consumed ones, then the rest.
  have hbits : streamBits (sunk ++ tail) =
      consumed ++ ((decCurBits d) ++ streamBits (decUnread d) ++ streamBits tail) := by
    simp only [streamBits, hsunk, List.flatMap_append] at hread ⊢
    rw [hread]
    simp only [List.append_assoc]
  have hinput : input.length =
      (decodeFrom (streamBits (sunk ++ tail)) initialWindow).1.length - 256 := by
    rw [← hdecode]
    simp [decode]
  have hwin : initialWindow.length = 256 := List.length_replicate
  -- Whole symbols, then `extra` bits of the symbol in progress.
  have hwhole : ∀ extra, consumed = symbolsBits symbols ++ extra →
      out = expand symbols → d.state ≠ Decoder.YIELD_BACKREF →
      (out.length : Int) + (decPendingOutput d) ≤ input.length := by
    intro extra hconsumed hout hstate
    have hle := applyAll_length_le_DecInvPrefix valid
      (extra ++ ((decCurBits d) ++ streamBits (decUnread d) ++ streamBits tail))
    rw [← List.append_assoc, ← hconsumed, ← hbits] at hle
    rw [applyAll_initial, List.length_append, hwin] at hle
    simp only [decPendingOutput, hstate, if_false, hout]
    omega
  rcases phase with ⟨hs, hc, ho⟩ | ⟨hs, hc, ho⟩ | ⟨hs, _, hc, ho⟩ | ⟨hs, _, _, _, hc, ho⟩ |
      ⟨hs, length, hl1, hl16, hi1, hi256, hc1, hcl, hc, ho⟩
  · exact hwhole [] (by simp [hc]) ho (by simp [hs, Decoder.TAG_BIT, Decoder.YIELD_BACKREF])
  · exact hwhole _ hc ho (by simp [hs, Decoder.YIELD_LITERAL, Decoder.YIELD_BACKREF])
  · exact hwhole _ hc ho (by simp [hs, Decoder.BACKREF_INDEX_LSB, Decoder.YIELD_BACKREF])
  · exact hwhole _ hc ho (by simp [hs, Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF])
  · -- The back-reference in progress is decoded whole; `output_count` bytes of
    -- its copy are still to push.
    have hvalid : ∀ symbol ∈ symbols ++ [.backref d.outputIndex.toNat length],
        symbol.Valid := by
      intro symbol hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact valid symbol hmem
      · simp only [List.mem_singleton] at hmem
        subst hmem
        simp only [Symbol.Valid]
        omega
    have hle := applyAll_length_le_DecInvPrefix hvalid ((decCurBits d) ++ streamBits (decUnread d) ++ streamBits tail)
    rw [← hc, ← hbits] at hle
    have happ : applyAll initialWindow (symbols ++ [.backref d.outputIndex.toNat length]) =
        copyBack (applyAll initialWindow symbols) d.outputIndex.toNat length := by
      simp [applyAll, Symbol.apply]
    have hhist : (applyAll initialWindow symbols).length = 256 + (expand symbols).length := by
      rw [applyAll_initial, List.length_append, hwin]
    rw [happ, copyBack_length, hhist] at hle
    rw [ho, List.length_drop, copyBack_length, hhist]
    simp only [decPendingOutput, hs, if_true]
    omega

theorem decInv_reset : DecInv [] [] Dec.zero ∧ DecStuck Dec.zero := by
  have h_zeros : ∀ n, ByteString (List.replicate n 0) := by
    intro n value h_mem
    rw [List.eq_of_mem_replicate h_mem]
    decide
  refine ⟨⟨?_, h_zeros 0, h_zeros 0, ?_, [], [], [], ?_⟩, ?_⟩
  · refine ⟨List.length_replicate, List.length_replicate, h_zeros 32, h_zeros 256, ?_⟩
    refine ⟨Int.le_refl _, by decide, fun _ => rfl, fun h => absurd rfl h,
      Int.le_refl _, by decide, Or.inl rfl, Int.le_refl _, by decide, Int.le_refl _, by decide, Int.le_refl _, by decide,
      Or.inl rfl⟩
  · refine ⟨rfl, fun back _ _ => ?_⟩
    show (List.replicate 256 (0 : Int)).getD _ 0 = (List.replicate 256 (0 : Int) ++ []).getD _ 0
    simp only [List.append_nil, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> split <;> rfl
  · refine ⟨rfl, rfl, fun _ h => absurd h List.not_mem_nil, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, by decide⟩

/-- `DecWf` survives a new state and output index, both in range. -/
theorem decWf_with_DecInvTagBit {d : Dec} {s oi : Int} (wf : DecWf d)
    (stateOk : s = Decoder.TAG_BIT ∨ s = Decoder.YIELD_LITERAL ∨
      s = Decoder.BACKREF_INDEX_LSB ∨ s = Decoder.BACKREF_COUNT_LSB ∨ s = Decoder.YIELD_BACKREF)
    (low : 0 ≤ oi) (high : oi < 65536) :
    DecWf { d with state := s, outputIndex := oi } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, h16, h17, _⟩ := wf
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, low, high, h16, h17, stateOk⟩

theorem decInv_tagBit {sunk out bytes : List Int} {d d1 : Dec} {count bufSize next : Int}
    (inv : DecInv sunk out d) (state : d.state = Decoder.TAG_BIT)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) (bufFits : FitsSize bufSize)
    (step : decStep d count bufSize = some (next, d1, bytes)) :
    DecInv sunk (out ++ bytes) { d1 with state := BV.norm 8 next } ∧
      (BV.norm 8 next = d.state → DecStuck d ∧ d1 = d ∧ bytes = []) := by
  obtain ⟨wf, sunkBytes, outBytes, window, read, symbols, consumed, sunkEq, readBits, valid,
    phase⟩ := inv
  have spec := getBits_spec (count := 1) wf ⟨by decide, by decide⟩
  simp only [decStep, if_pos state, Option.some.injEq, Prod.mk.injEq] at step
  obtain ⟨nextEq, d1Eq, rfl⟩ := step
  subst nextEq d1Eq
  rw [List.append_nil]
  rcases Nat.lt_or_ge (decAvail d).length (1 : Int).toNat with short | long
  · obtain ⟨bits, same⟩ := spec.1 short
    have tag : (stTagBit d).1 = Decoder.TAG_BIT := by simp [stTagBit, bits]
    have dec : (stTagBit d).2 = d := by simp [stTagBit, bits, same]
    rw [tag, dec]
    have keep : ({ d with state := BV.norm 8 Decoder.TAG_BIT } : Dec) = d := by
      cases d; simp_all [Decoder.TAG_BIT, bvx_norm]
    rw [keep]
    refine ⟨⟨wf, sunkBytes, outBytes, window, read, symbols, consumed, sunkEq, readBits, valid,
      phase⟩, fun _ => ⟨Or.inl ⟨state, short⟩, rfl, rfl⟩⟩
  · obtain ⟨bits, availEq, ⟨loaded, unreadEq, curEq⟩, stateEq, outIdx, outCnt, headEq, winEq,
      wf'⟩ := spec.2 long
    obtain ⟨b, rest, availCons⟩ : ∃ b rest, (decAvail d) = b :: rest := by
      cases h : (decAvail d) with
      | nil => rw [h] at long; exact absurd long (by decide)
      | cons b rest => exact ⟨b, rest, rfl⟩
    have takeOne : (decAvail d).take (1 : Int).toNat = [b] := by rw [availCons]; rfl
    rw [takeOne] at bits curEq
    have consumedEq : consumed = symbolsBits symbols ∧ out = expand symbols := by
      rcases phase with ⟨_, phase⟩ | ⟨other, _⟩ | ⟨other, _⟩ | ⟨other, _⟩ | ⟨other, _⟩ <;>
        first | exact phase | (rw [state] at other; exact absurd other (by decide))
    have sunkEq' : sunk = (read ++ loaded) ++ (decUnread (getBits d 1).2) := by
      rw [sunkEq, unreadEq, List.append_assoc]
    have readBits' : streamBits (read ++ loaded) = (consumed ++ [b]) ++ (decCurBits (getBits d 1).2) := by
      rw [show streamBits (read ++ loaded) = streamBits read ++ streamBits loaded by
        simp [streamBits], readBits, List.append_assoc, curEq, List.append_assoc]
    have window' : ∀ {s oi : Int}, WindowHolds { (getBits d 1).2 with state := s, outputIndex := oi } out := by
      intro s oi
      unfold WindowHolds at window ⊢
      rw [show ({ (getBits d 1).2 with state := s, outputIndex := oi } : Dec).headIndex = d.headIndex from headEq,
        show ({ (getBits d 1).2 with state := s, outputIndex := oi } : Dec).window = d.window from winEq]
      exact window
    cases b with
    | true =>
        have tag : stTagBit d = (Decoder.YIELD_LITERAL, (getBits d 1).2) := by
          simp [stTagBit, bits, bitsValue, NO_BITS]
        rw [tag]; dsimp only
        refine ⟨⟨decWf_with_DecInvTagBit wf' (Or.inr (Or.inl rfl)) wf'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            wf'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, sunkBytes, by simpa using outBytes, window',
            read ++ loaded, symbols, consumed ++ [true], sunkEq', readBits', valid, ?_⟩, ?_⟩
        · exact Or.inr (Or.inl ⟨rfl, by rw [consumedEq.1], consumedEq.2⟩)
        · intro h; rw [state] at h; exact absurd h (by decide)
    | false =>
        have tag : stTagBit d = (Decoder.BACKREF_INDEX_LSB, { (getBits d 1).2 with outputIndex := 0 }) := by
          simp [stTagBit, bits, bitsValue, NO_BITS]
        rw [tag]; dsimp only
        refine ⟨⟨decWf_with_DecInvTagBit wf' (Or.inr (Or.inr (Or.inl rfl))) (Int.le_refl 0) (by decide),
            sunkBytes, by simpa using outBytes, window',
            read ++ loaded, symbols, consumed ++ [false], sunkEq', readBits', valid, ?_⟩, ?_⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by rw [consumedEq.1], consumedEq.2⟩))
        · intro h; rw [state] at h; exact absurd h (by decide)

/-- `head_index & 255`: the window slot of `head_index`. -/
theorem and255_DecInvYieldLiteral (h : Int) : BV.binaryTotal 32 .and h 255 = h % 4294967296 % 256 := by
  simp only [BV.binaryTotal, show (255 : Int) = 2 ^ 8 - 1 from rfl,
    Lib.bvBinop_and_mask (show 8 ≤ 32 by decide)]
  omega

/-- `head_index + 1` on 16 bits. -/
theorem add16_one_DecInvYieldLiteral {h : Int} : BV.binaryTotal 16 .add h 1 = (h + 1) % 65536 := by
  rw [bvx_add]; rfl

/-- The byte read, masked and narrowed, is itself. -/
theorem norm_and255_DecInvYieldLiteral {h : Int} (h0 : 0 ≤ h) (h1 : h < 256) :
    BV.norm 8 (BV.binaryTotal 16 .and h 0xFF) = h := by
  simp only [BV.binaryTotal, show (0xFF : Int) = 2 ^ 8 - 1 from rfl,
    Lib.bvBinop_and_mask (show 8 ≤ 16 by decide), bvx_norm]
  omega

/-- The room test of `st_yield_literal` on sizes. -/
theorem ult64_DecInvYieldLiteral {a b : Int} (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b < 18446744073709551616) :
    BV.relation 64 .ult a b = decide (a < b) := by
  rw [bvx_ult]
  congr 1
  apply propext
  omega

/-- The accumulator of `bitsValue` gains one bit per step. -/
theorem foldl_bound_DecInvYieldLiteral (bits : List Bool) (acc k : Nat) (h : acc < 2 ^ k) :
    bits.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) acc < 2 ^ (k + bits.length) := by
  induction bits generalizing acc k with
  | nil => simpa using h
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [show k + (bs.length + 1) = (k + 1) + bs.length by omega]
    apply ih
    rw [Nat.pow_succ]; split <;> omega

/-- A value read from `n` bits is below `2 ^ n`. -/
theorem bitsValue_lt_DecInvYieldLiteral (bits : List Bool) : bitsValue bits < 2 ^ bits.length := by
  have := foldl_bound_DecInvYieldLiteral bits 0 0 (by decide)
  rw [bitsValue]; simpa using this

theorem decInv_yieldLiteral {sunk out bytes : List Int} {d d1 : Dec} {count bufSize next : Int}
    (inv : DecInv sunk out d) (state : d.state = Decoder.YIELD_LITERAL)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) (bufFits : FitsSize bufSize)
    (step : decStep d count bufSize = some (next, d1, bytes)) :
    DecInv sunk (out ++ bytes) { d1 with state := BV.norm 8 next } ∧
      (BV.norm 8 next = d.state → (bufSize ≤ count ∨ DecStuck d) ∧ d1 = d ∧ bytes = []) := by
  have notTag : d.state ≠ Decoder.TAG_BIT := by simp [state, Decoder.TAG_BIT, Decoder.YIELD_LITERAL]
  rw [decStep, if_neg notTag, if_pos state, Option.some.injEq, stYieldLiteral,
    ult64_DecInvYieldLiteral countRange.1 countRange.2 bufFits.2] at step
  have keep : { d with state := BV.norm 8 Decoder.YIELD_LITERAL } = d := by
    rw [← state]; cases d; simp_all [bvx_norm, Decoder.YIELD_LITERAL]
  by_cases room : count < bufSize
  · rw [if_pos (decide_eq_true room)] at step
    obtain ⟨wf, sunkBytes, outBytes, ⟨headEq, windowEq⟩, read, symbols, consumed, sunkEq, readBits,
      valid, phase⟩ := id inv
    have spec := getBits_spec wf (count := 8) ⟨by decide, by decide⟩
    simp only [show Int.toNat 8 = 8 from rfl] at spec
    rcases fetched : getBits d 8 with ⟨byte, d'⟩
    rw [fetched] at step spec
    by_cases enough : 8 ≤ (decAvail d).length
    · obtain ⟨byteEq, availEq, ⟨loaded, unreadEq, bitsEq⟩, stateEq, -, -, headEq', windowEq',
        wf'⟩ := spec.2 enough
      simp only at byteEq availEq unreadEq bitsEq stateEq headEq' windowEq' wf'
      have takeLength : ((decAvail d).take 8).length = 8 := by simp; omega
      have valueLt : bitsValue ((decAvail d).take 8) < 256 := by
        simpa [takeLength] using bitsValue_lt_DecInvYieldLiteral ((decAvail d).take 8)
      subst byteEq
      dsimp only at step
      rw [if_neg (by simp [NO_BITS]; omega)] at step
      simp only [Prod.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl⟩ := step
      obtain ⟨consumedEq, outEq⟩ : consumed = symbolsBits symbols ++ [true] ∧ out = expand symbols := by
        rcases phase with h | h | h | h | h <;>
          simp_all [Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
            Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF]
      rw [norm_and255_DecInvYieldLiteral (by omega) (by omega)]
      refine ⟨?_, fun same => by simp [state, bvx_norm, Decoder.TAG_BIT, Decoder.YIELD_LITERAL] at same⟩
      have initLength : initialWindow.length = 256 := List.length_replicate
      refine ⟨?_, sunkBytes, ?_, ?_, read ++ loaded, symbols ++ [.literal (bitsValue ((decAvail d).take 8))],
        symbolsBits symbols ++ true :: (decAvail d).take 8, ?_, ?_, ?_, Or.inl ⟨rfl, ?_, ?_⟩⟩
      · obtain ⟨inLength, windowLength, inBytes, windowBytes, sizeLow, sizeHigh, emptyIndex, index,
          byteLow, byteHigh, bitIndex, -, -, outIndexLow, outIndexHigh, outCountLow, outCountHigh,
          -⟩ := wf'
        refine ⟨inLength, by simp [windowLength], inBytes, ?_, sizeLow, sizeHigh, emptyIndex, index,
          byteLow, byteHigh, bitIndex, ?_, ?_, outIndexLow, outIndexHigh, outCountLow, outCountHigh,
          Or.inl (by simp [bvx_norm, Decoder.TAG_BIT])⟩
        · intro value mem
          rcases List.mem_or_eq_of_mem_set mem with mem | rfl
          · exact windowBytes value mem
          · omega
        · simp only [add16_one_DecInvYieldLiteral]; omega
        · simp only [add16_one_DecInvYieldLiteral]; omega
      · intro value mem
        rcases List.mem_append.mp mem with mem | mem
        · exact outBytes value mem
        · simp only [List.mem_singleton] at mem; omega
      · have slotEq : (BV.binaryTotal 32 .and d'.headIndex 255).toNat = out.length % 256 := by
          rw [and255_DecInvYieldLiteral, headEq', headEq]; omega
        refine ⟨by
            simp only [List.length_append, List.length_singleton, add16_one_DecInvYieldLiteral, headEq', headEq]
            omega, fun back low high => ?_⟩
        simp only [slotEq, windowEq', List.length_append, List.length_singleton]
        have windowLength : d.window.length = 256 := wf.2.1
        rcases Nat.lt_or_ge back 2 with one | two
        · obtain rfl : back = 1 := by omega
          rw [show (out.length + 1 + 256 - 1) % 256 = out.length % 256 by omega,
            List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), List.getD_eq_getElem?_getD,
            ← List.append_assoc, List.getElem?_append_right (by simp [initLength]; omega)]
          simp [initLength, show out.length + 256 - (256 + out.length) = 0 by omega]
        · have previous := windowEq (back - 1) (by omega) (by omega)
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at previous
          rw [show out.length + 1 + 256 - back = out.length + 256 - (back - 1) by omega,
            List.getD_eq_getElem?_getD,
            List.getElem?_set_ne (show out.length % 256 ≠ (out.length + 256 - (back - 1)) % 256 by omega),
            previous, List.getD_eq_getElem?_getD, ← List.append_assoc]
          have inside : out.length + 256 - (back - 1) < (initialWindow ++ out).length := by
            simp [initLength]; omega
          rw [List.getElem?_append_left inside]
      · rw [sunkEq, unreadEq, List.append_assoc]; rfl
      · show streamBits (read ++ loaded) = _ ++ (decCurBits d')
        rw [streamBits, List.flatMap_append, ← streamBits, ← streamBits, readBits, consumedEq,
          List.append_assoc, bitsEq]
        simp
      · intro symbol mem
        rcases List.mem_append.mp mem with mem | mem
        · exact valid symbol mem
        · simp only [List.mem_singleton] at mem; subst mem; exact valueLt
      · simp [symbolsBits, Symbol.bits, natBits_bitsValue takeLength]
      · have extend : applyAll initialWindow (symbols ++ [.literal (bitsValue ((decAvail d).take 8))]) =
            applyAll initialWindow symbols ++ [(bitsValue ((decAvail d).take 8) : Int)] := by
          simp [applyAll, List.foldl_append, Symbol.apply]
        rw [expand, extend, applyAll_initial, ← outEq, List.append_assoc,
          List.drop_left' initLength]
    · obtain ⟨byteEq, dEq⟩ := spec.1 (by omega)
      simp only at byteEq dEq
      subst byteEq dEq
      dsimp only at step
      rw [if_pos rfl] at step
      simp only [Prod.mk.injEq] at step
      obtain ⟨rfl, rfl, rfl⟩ := step
      rw [keep, List.append_nil]
      exact ⟨inv, fun _ => ⟨Or.inr (Or.inr (Or.inl ⟨state, by omega⟩)), rfl, rfl⟩⟩
  · rw [if_neg (by simpa using room)] at step
    simp only [Prod.mk.injEq] at step
    obtain ⟨rfl, rfl, rfl⟩ := step
    rw [keep, List.append_nil]
    exact ⟨inv, fun _ => ⟨Or.inl (by omega), rfl, rfl⟩⟩

/-- A byte is its own `uint8_t` cast. -/
theorem norm8_of_byte_DecInvYieldBackref {value : Int} (nonneg : 0 ≤ value) (below : value < 256) :
    BV.norm 8 value = value := by
  rw [bvx_norm]; omega

/-- A `uint8_t` cast is a byte. -/
theorem norm8_range_DecInvYieldBackref (value : Int) : 0 ≤ BV.norm 8 value ∧ BV.norm 8 value < 256 := by
  simp only [bvx_norm, Int.reducePow]; omega

/-- `head_index + 1` in 16 bits. -/
theorem add16_one_DecInvYieldBackref (value : Int) :
    BV.binaryTotal 16 .add value 1 = (value + 1) % 65536 := by
  simp only [bvx_add, Int.reducePow]

/-- A 16-bit subtraction that does not wrap. -/
theorem sub16_eq_DecInvYieldBackref {left right : Int} (range : 0 ≤ right ∧ right ≤ left)
    (below : left < 65536) :
    BV.binaryTotal 16 .sub left right = left - right := by
  simp only [bvx_sub, Int.reducePow]; omega

/-- A 64-bit subtraction that does not wrap. -/
theorem sub64_eq_DecInvYieldBackref {left right : Int} (range : 0 ≤ right ∧ right ≤ left)
    (fits : FitsSize left) : BV.binaryTotal 64 .sub left right = left - right := by
  obtain ⟨_, below⟩ := fits
  simp only [bvx_sub, Int.reducePow]; omega

/-- The unsigned 64-bit comparison of two `size_t` values. -/
theorem ult64_eq_DecInvYieldBackref {left right : Int} (leftFits : FitsSize left)
    (rightFits : FitsSize right) :
    BV.relation 64 .ult left right = decide (left < right) := by
  obtain ⟨_, _⟩ := leftFits
  obtain ⟨_, _⟩ := rightFits
  simp only [bvx_ult, Int.reducePow, decide_eq_decide]; omega

theorem and255_DecInvYieldBackref (value : Nat) : value &&& 255 = value % 256 :=
  Nat.and_two_pow_sub_one_eq_mod value 8

/-- The window slot of a position: `& 255` is the remainder modulo 256. -/
theorem slot_eq_DecInvYieldBackref (value : Int) :
    BV.binaryTotal 32 .and value 255 = value % 256 := by
  change Int.ofNat ((BitVec.ofInt 32 value &&& BitVec.ofInt 32 255).toNat) = _
  simp only [BitVec.toNat_and, BitVec.toNat_ofInt, Int.ofNat_eq_natCast, Nat.reducePow]
  rw [show ((255 : Int) % ((4294967296 : Nat) : Int)).toNat = 255 by decide, and255_DecInvYieldBackref]
  omega

/-- The slot `back` positions behind `head`. -/
theorem from_eq_DecInvYieldBackref (head back : Int) :
    BV.binaryTotal 32 .and (BV.binaryTotal 32 .sub head back) 255 = (head - back) % 256 := by
  rw [slot_eq_DecInvYieldBackref]
  change (Int.ofNat ((BitVec.ofInt 32 head - BitVec.ofInt 32 back).toNat)) % 256 = _
  simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, Int.ofNat_eq_natCast, Nat.reducePow]
  omega

/-- A copy of `first + second` bytes is a copy of `first` bytes, then of `second`. -/
theorem copyBack_add_DecInvYieldBackref (distance first second : Nat) :
    ∀ history : List Int,
      copyBack history distance (first + second) =
        copyBack (copyBack history distance first) distance second := by
  induction first with
  | zero => intro history; simp [copyBack]
  | succ first ih =>
      intro history
      rw [Nat.succ_add]
      exact ih _

/-- A copy only appends to the history. -/
theorem copyBack_prefix_DecInvYieldBackref (distance : Nat) :
    ∀ (count : Nat) (history : List Int), history <+: copyBack history distance count
  | 0, history => List.prefix_refl history
  | count + 1, history =>
      (List.prefix_append history _).trans (copyBack_prefix_DecInvYieldBackref distance count _)

/-- Every cell of a byte string, out of range included, is a byte. -/
theorem getD_byte_DecInvYieldBackref {values : List Int} (bytes : ByteString values) (index : Nat) :
    0 ≤ values.getD index 0 ∧ values.getD index 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases found : values[index]? with
  | none => simp
  | some value => exact bytes value (List.mem_of_getElem? found)

/-- Storing a byte keeps a byte string. -/
theorem byteString_set_DecInvYieldBackref {values : List Int} (bytes : ByteString values) (index : Nat)
    {value : Int} (byte : 0 ≤ value ∧ value < 256) : ByteString (values.set index value) := by
  intro element member
  rcases List.mem_or_eq_of_mem_set member with old | new
  · exact bytes element old
  · exact new ▸ byte

theorem initialWindow_length_DecInvYieldBackref : initialWindow.length = 256 := List.length_replicate

/-- One pass of the copy loop appends the byte `distance` back in the history,
and the window follows. -/
theorem copyStep_DecInvYieldBackref {d : Dec} {out : List Int} {distance : Nat}
    (distanceRange : 1 ≤ distance ∧ distance ≤ 256) (index : d.outputIndex = distance)
    (windowLength : d.window.length = 256) (windowBytes : ByteString d.window)
    (holds : WindowHolds d out) :
    let source := BV.binaryTotal 32 .and (BV.binaryTotal 32 .sub d.headIndex d.outputIndex) 255
    let byte := BV.norm 8 (d.window.getD source.toNat 0)
    let slot := BV.binaryTotal 32 .and d.headIndex 255
    let next := { d with window := d.window.set slot.toNat byte,
                         headIndex := BV.binaryTotal 16 .add d.headIndex 1 }
    byte = (initialWindow ++ out).getD ((initialWindow ++ out).length - distance) 0 ∧
      next.window.length = 256 ∧ ByteString next.window ∧ WindowHolds next (out ++ [byte]) := by
  intro source byte slot next
  obtain ⟨head, cells⟩ := holds
  have sourceEq : source.toNat = (out.length + 256 - distance) % 256 := by
    simp only [source, from_eq_DecInvYieldBackref, head, index]
    omega
  have slotEq : slot.toNat = out.length % 256 := by
    simp only [slot, slot_eq_DecInvYieldBackref, head]
    omega
  have byteEq : byte = (initialWindow ++ out).getD (out.length + 256 - distance) 0 := by
    have read := cells distance distanceRange.1 distanceRange.2
    obtain ⟨low, high⟩ := getD_byte_DecInvYieldBackref windowBytes source.toNat
    change BV.norm 8 (d.window.getD source.toNat 0) = _
    rw [norm8_of_byte_DecInvYieldBackref low high, sourceEq, read]
  have historyLength : (initialWindow ++ out).length = out.length + 256 := by
    simp [initialWindow_length_DecInvYieldBackref]; omega
  refine ⟨by rw [historyLength]; exact byteEq, by simp [next, windowLength],
    byteString_set_DecInvYieldBackref windowBytes _ (norm8_range_DecInvYieldBackref _), ?_, ?_⟩
  · simp only [next, add16_one_DecInvYieldBackref, head, List.length_append, List.length_singleton]
    omega
  · intro back low high
    simp only [next, List.length_append, List.length_singleton]
    by_cases newest : back = 1
    · subst newest
      have same : (out.length + 1 + 256 - 1) % 256 = slot.toNat := by rw [slotEq]; omega
      have inside : slot.toNat < d.window.length := by rw [slotEq, windowLength]; omega
      have last : (initialWindow ++ out ++ [byte]).getD (out.length + 1 + 256 - 1) 0 = byte := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [historyLength]; omega)]
        simp [historyLength]
      rw [same, List.getD_eq_getElem?_getD, List.getElem?_set_self inside, ← List.append_assoc,
        last]
      rfl
    · have old := cells (back - 1) (by omega) (by omega)
      have shifted : out.length + 1 + 256 - back = out.length + 256 - (back - 1) := by omega
      have apart : slot.toNat ≠ (out.length + 256 - (back - 1)) % 256 := by rw [slotEq]; omega
      have keep : (initialWindow ++ out ++ [byte]).getD (out.length + 256 - (back - 1)) 0 =
          (initialWindow ++ out).getD (out.length + 256 - (back - 1)) 0 := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [historyLength]; omega)]
      rw [shifted, List.getD_eq_getElem?_getD, List.getElem?_set_ne apart,
        ← List.getD_eq_getElem?_getD, old, ← List.append_assoc, keep]

/-- `copyStep_DecInvYieldBackref` as the first pass of the loop. -/
theorem backrefLoop_succ_DecInvYieldBackref {d : Dec} {out : List Int} {distance : Nat}
    (distanceRange : 1 ≤ distance ∧ distance ≤ 256) (index : d.outputIndex = distance)
    (windowLength : d.window.length = 256) (windowBytes : ByteString d.window)
    (holds : WindowHolds d out) (count : Nat) (pushed : List Int) :
    ∃ (window : List Int) (head byte : Int),
      backrefLoop (count + 1) d pushed =
        backrefLoop count { d with window := window, headIndex := head } (pushed ++ [byte]) ∧
      byte = (initialWindow ++ out).getD ((initialWindow ++ out).length - distance) 0 ∧
      window.length = 256 ∧ ByteString window ∧
      WindowHolds { d with window := window, headIndex := head } (out ++ [byte]) :=
  ⟨_, _, _, rfl, copyStep_DecInvYieldBackref distanceRange index windowLength windowBytes holds⟩

/-- `count` passes of the copy loop: the history grows by a copy of `count`
bytes from `distance` back, the window and `head_index` follow it, and nothing
else moves. -/
theorem backrefLoop_copies_DecInvYieldBackref {distance : Nat}
    (distanceRange : 1 ≤ distance ∧ distance ≤ 256) :
    ∀ (count : Nat) (d : Dec) (pushed out : List Int), d.outputIndex = distance →
      d.window.length = 256 → ByteString d.window → WindowHolds d out →
      ∃ (window : List Int) (head : Int) (copied : List Int),
        backrefLoop count d pushed =
          ({ d with window := window, headIndex := head }, pushed ++ copied) ∧
        window.length = 256 ∧ ByteString window ∧
        WindowHolds { d with window := window, headIndex := head } (out ++ copied) ∧
        initialWindow ++ out ++ copied = copyBack (initialWindow ++ out) distance count
  | 0, d, pushed, out, _, windowLength, windowBytes, holds =>
      ⟨d.window, d.headIndex, [], by simp [backrefLoop], windowLength, windowBytes,
        by simpa using holds, by simp [copyBack]⟩
  | count + 1, d, pushed, out, index, windowLength, windowBytes, holds => by
      obtain ⟨window, head, byte, first, byteEq, nextLength, nextBytes, nextHolds⟩ :=
        backrefLoop_succ_DecInvYieldBackref distanceRange index windowLength windowBytes holds count pushed
      obtain ⟨window', head', copied, loop, length, bytes, holds', history⟩ :=
        backrefLoop_copies_DecInvYieldBackref distanceRange count { d with window := window, headIndex := head }
          (pushed ++ [byte]) (out ++ [byte]) index nextLength nextBytes nextHolds
      refine ⟨window', head', byte :: copied, ?_, length, bytes, ?_, ?_⟩
      · rw [first, loop]
        simp
      · simpa using holds'
      · rw [copyBack, ← byteEq, List.append_assoc initialWindow out [byte], ← history]
        simp

/-- A copy of bytes is bytes. -/
theorem copyBack_bytes_DecInvYieldBackref (distance : Nat) :
    ∀ (count : Nat) (history : List Int), ByteString history →
      ByteString (copyBack history distance count)
  | 0, _, bytes => bytes
  | count + 1, history, bytes => by
      refine copyBack_bytes_DecInvYieldBackref distance count _ ?_
      intro value member
      rcases List.mem_append.1 member with old | new
      · exact bytes value old
      · rw [List.mem_singleton.1 new]
        exact getD_byte_DecInvYieldBackref bytes _

/-- The history under the copy in progress is the initial window then the
output so far. -/
theorem history_eq_DecInvYieldBackref {symbols : List Symbol} {out : List Int} {distance done : Nat}
    (outEq : out = (copyBack (applyAll initialWindow symbols) distance done).drop 256) :
    copyBack (applyAll initialWindow symbols) distance done = initialWindow ++ out := by
  have front : initialWindow <+: copyBack (applyAll initialWindow symbols) distance done := by
    rw [applyAll_initial]
    exact (List.prefix_append _ _).trans (copyBack_prefix_DecInvYieldBackref distance done _)
  obtain ⟨rest, restEq⟩ := front
  rw [← restEq] at outEq ⊢
  rw [outEq, ← initialWindow_length_DecInvYieldBackref, List.drop_left]

theorem decInv_yieldBackref {sunk out bytes : List Int} {d d1 : Dec} {count bufSize next : Int}
    (inv : DecInv sunk out d) (state : d.state = Decoder.YIELD_BACKREF)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) (bufFits : FitsSize bufSize)
    (step : decStep d count bufSize = some (next, d1, bytes)) :
    DecInv sunk (out ++ bytes) { d1 with state := BV.norm 8 next } ∧
      (BV.norm 8 next = d.state → bufSize ≤ count + bytes.length) := by
  obtain ⟨wf, sunkBytes, outBytes, holds, read, symbols, consumed, sunkEq, readBits, valid,
    phase⟩ := id inv
  obtain ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh, emptyIndex,
    indexRange, byteLow, byteHigh, bitIndex, headLow, headHigh, indexLow, indexHigh,
    countLow, countHigh, -⟩ := wf
  obtain ⟨length, lengthLow, lengthHigh, distanceLow, distanceHigh, pendingLow, pendingHigh,
      consumedEq, outEq⟩ :
      ∃ length : Nat, 1 ≤ length ∧ length ≤ 16 ∧
        1 ≤ d.outputIndex ∧ d.outputIndex ≤ 256 ∧
        1 ≤ d.outputCount ∧ d.outputCount ≤ length ∧
        consumed = symbolsBits (symbols ++ [.backref d.outputIndex.toNat length]) ∧
        out = (copyBack (applyAll initialWindow symbols) d.outputIndex.toNat
          (length - d.outputCount.toNat)).drop 256 := by
    rcases phase with ⟨other, -⟩ | ⟨other, -⟩ | ⟨other, -⟩ | ⟨other, -⟩ | ⟨-, phase⟩
    all_goals first
      | exact phase
      | (rw [state] at other; exact absurd other (by decide))
  have stepEq : stYieldBackref d count bufSize = (next, d1, bytes) := by
    simpa [decStep, state, Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
      Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF] using step
  have roomFits : FitsSize (bufSize - count) := by
    obtain ⟨_, _⟩ := bufFits
    constructor <;> omega
  unfold stYieldBackref at stepEq
  dsimp only at stepEq
  rw [sub64_eq_DecInvYieldBackref countRange bufFits, ult64_eq_DecInvYieldBackref (by constructor <;> omega) roomFits] at stepEq
  rw [ult64_eq_DecInvYieldBackref (by constructor <;> omega) roomFits] at stepEq
  by_cases full : bufSize - count ≤ 0
  · have room : ¬ 0 < bufSize - count := by omega
    simp only [room, decide_false, Bool.false_eq_true, if_false, Prod.mk.injEq] at stepEq
    obtain ⟨rfl, rfl, rfl⟩ := stepEq
    have same : BV.norm 8 Decoder.YIELD_BACKREF = d.state := by rw [state]; rfl
    rw [same, List.append_nil]
    exact ⟨inv, fun _ => by simp; omega⟩
  have room : 0 < bufSize - count := by omega
  simp only [room, decide_true, if_true] at stepEq
  generalize nEq : (if decide (d.outputCount < bufSize - count) = true then d.outputCount
    else bufSize - count) = n at stepEq
  have nRange : 0 ≤ n ∧ n ≤ d.outputCount ∧ n ≤ bufSize - count ∧
      (n = d.outputCount ∨ n = bufSize - count) := by
    rw [← nEq]
    split <;> simp_all <;> omega
  obtain ⟨window, head, copied, loop, windowLength', windowBytes', holds', history⟩ :=
    backrefLoop_copies_DecInvYieldBackref (distance := d.outputIndex.toNat) (by omega) n.toNat d [] out
      (by omega) windowLength windowBytes holds
  rw [loop] at stepEq
  dsimp only at stepEq
  rw [sub16_eq_DecInvYieldBackref (by omega) countHigh] at stepEq
  have base := history_eq_DecInvYieldBackref outEq
  have copiedLength : copied.length = n.toNat := by
    have lengths := congrArg List.length history
    simp only [List.length_append, copyBack_length] at lengths
    omega
  have outBytes' : ByteString (out ++ copied) := by
    have historyBytes : ByteString (initialWindow ++ out) := by
      intro value member
      rcases List.mem_append.1 member with zero | old
      · rw [List.eq_of_mem_replicate zero]
        decide
      · exact outBytes value old
    have copyBytes := copyBack_bytes_DecInvYieldBackref d.outputIndex.toNat n.toNat _ historyBytes
    rw [← history, List.append_assoc] at copyBytes
    exact fun value member => copyBytes value (List.mem_append_right _ member)
  have headRange : 0 ≤ head ∧ head < 65536 := by
    have headEq : head = ((out ++ copied).length : Int) % 65536 := holds'.1
    omega
  by_cases finished : d.outputCount - n = 0
  · simp only [finished, if_true, Prod.mk.injEq] at stepEq
    obtain ⟨rfl, rfl, rfl⟩ := stepEq
    have stateEq : BV.norm 8 Decoder.TAG_BIT = Decoder.TAG_BIT := rfl
    have expandEq : out ++ ([] ++ copied) =
        expand (symbols ++ [.backref d.outputIndex.toNat length]) := by
      have whole : length = (length - d.outputCount.toNat) + n.toNat := by omega
      simp only [expand, applyAll, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Symbol.apply]
      rw [← applyAll, whole, copyBack_add_DecInvYieldBackref, base, ← history, List.append_assoc,
        ← initialWindow_length_DecInvYieldBackref, List.drop_left, List.nil_append]
    refine ⟨⟨⟨inputLength, windowLength', inputBytes, windowBytes', sizeLow, sizeHigh, emptyIndex,
      indexRange, byteLow, byteHigh, bitIndex, headRange.1, headRange.2, indexLow, indexHigh,
      (show (0 : Int) ≤ 0 by omega), (show (0 : Int) < 65536 by omega), Or.inl stateEq⟩,
      sunkBytes, by simpa using outBytes', holds', read,
      symbols ++ [.backref d.outputIndex.toNat length], consumed, sunkEq, readBits, ?_,
      Or.inl ⟨stateEq, consumedEq, expandEq⟩⟩,
      fun same => absurd (same.trans state) (by decide)⟩
    intro symbol member
    rcases List.mem_append.1 member with old | new
    · exact valid symbol old
    · rw [List.mem_singleton.1 new]
      exact ⟨by omega, by omega, lengthLow, lengthHigh⟩
  · simp only [finished, if_false, Prod.mk.injEq] at stepEq
    obtain ⟨rfl, rfl, rfl⟩ := stepEq
    have stateEq : BV.norm 8 Decoder.YIELD_BACKREF = Decoder.YIELD_BACKREF := rfl
    have outEq' : out ++ ([] ++ copied) = (copyBack (applyAll initialWindow symbols)
        d.outputIndex.toNat (length - (d.outputCount - n).toNat)).drop 256 := by
      have whole : length - (d.outputCount - n).toNat =
          (length - d.outputCount.toNat) + n.toNat := by omega
      rw [whole, copyBack_add_DecInvYieldBackref, base, ← history, List.append_assoc,
        ← initialWindow_length_DecInvYieldBackref, List.drop_left, List.nil_append]
    refine ⟨⟨⟨inputLength, windowLength', inputBytes, windowBytes', sizeLow, sizeHigh, emptyIndex,
      indexRange, byteLow, byteHigh, bitIndex, headRange.1, headRange.2, indexLow, indexHigh,
      (show 0 ≤ d.outputCount - n by omega), (show d.outputCount - n < 65536 by omega),
      Or.inr (Or.inr (Or.inr (Or.inr stateEq)))⟩, sunkBytes,
      by simpa using outBytes', holds', read, symbols, consumed, sunkEq, readBits, valid,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨stateEq, length, lengthLow, lengthHigh, distanceLow,
        distanceHigh, (show 1 ≤ d.outputCount - n by omega),
        (show d.outputCount - n ≤ length by omega), consumedEq, outEq'⟩)))⟩, fun _ => ?_⟩
    simp only [List.nil_append, copiedLength]
    omega

/-- The states a well-formed decoder can be in. -/
theorem decWf_state_DecInvRun {d : Dec} (wf : DecWf d) :
    d.state = Decoder.TAG_BIT ∨ d.state = Decoder.YIELD_LITERAL ∨
      d.state = Decoder.BACKREF_INDEX_LSB ∨ d.state = Decoder.BACKREF_COUNT_LSB ∨
      d.state = Decoder.YIELD_BACKREF := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := wf
  exact h

theorem decInv_run {bufSize : Int} {d final : Dec} {pushed finalPushed : List Int} {result : Int}
    (run : DecRun bufSize d pushed final finalPushed result)
    {sunk out stream input : List Int}
    (inv : DecInv sunk (out ++ pushed) d) (fed : sunk <+: stream)
    (decodes : Decodes stream input) (pushedRange : (pushed.length : Int) ≤ bufSize)
    (bufFits : FitsSize bufSize) (room : (input.length : Int) < out.length + bufSize) :
    result = Decoder.POLL_EMPTY ∧ DecInv sunk (out ++ finalPushed) final ∧ DecStuck final := by
  -- Every decoder the poll reaches has pushed less than a full buffer.
  have below : ∀ {p : List Int} {e : Dec}, DecInv sunk (out ++ p) e → (p.length : Int) < bufSize := by
    intro p e h
    have bound := decInv_prefix h fed decodes
    have pending : 0 ≤ (decPendingOutput e) := by
      obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hoc, -⟩, -⟩ := h
      unfold decPendingOutput; split <;> omega
    simp only [List.length_append, Int.natCast_add] at bound
    omega
  induction run with
  | @stop d pushed next d1 bytes hstep hsame =>
    have lt := below inv
    have range : 0 ≤ (pushed.length : Int) ∧ (pushed.length : Int) ≤ bufSize := ⟨by omega, by omega⟩
    -- a stuck pass: the decoder did not move and pushed nothing
    have finish : DecStuck d → d1 = d → bytes = [] →
        (if ((pushed ++ bytes).length : Int) = bufSize then Decoder.POLL_MORE
            else Decoder.POLL_EMPTY) = Decoder.POLL_EMPTY ∧
          DecInv sunk (out ++ (pushed ++ bytes)) { d1 with state := BV.norm 8 next } ∧
          DecStuck { d1 with state := BV.norm 8 next } := by
      rintro stuck rfl rfl
      have hd : { d1 with state := BV.norm 8 next } = d1 := by rw [hsame]
      rw [hd, List.append_nil, if_neg (by omega)]
      exact ⟨rfl, inv, stuck⟩
    rcases decWf_state_DecInvRun inv.1 with st | st | st | st | st
    · obtain ⟨-, h⟩ := decInv_tagBit inv st range bufFits hstep
      obtain ⟨stuck, e1, e2⟩ := h hsame
      exact finish stuck e1 e2
    · obtain ⟨-, h⟩ := decInv_yieldLiteral inv st range bufFits hstep
      obtain ⟨stuck, e1, e2⟩ := h hsame
      exact finish (stuck.resolve_left (by omega)) e1 e2
    · obtain ⟨-, h⟩ := decInv_indexLsb inv st range bufFits hstep
      obtain ⟨stuck, e1, e2⟩ := h hsame
      exact finish stuck e1 e2
    · obtain ⟨-, h⟩ := decInv_countLsb inv st range bufFits hstep
      obtain ⟨stuck, e1, e2⟩ := h hsame
      exact finish stuck e1 e2
    · -- a full buffer, excluded by the bound
      obtain ⟨inv1, h⟩ := decInv_yieldBackref inv st range bufFits hstep
      have full := h hsame
      have lt1 := below (p := pushed ++ bytes) (by rwa [← List.append_assoc])
      simp only [List.length_append, Int.natCast_add] at lt1
      omega
  | @step d pushed next d1 bytes final finalPushed result hstep hmoved _ ih =>
    have lt := below inv
    have range : 0 ≤ (pushed.length : Int) ∧ (pushed.length : Int) ≤ bufSize := ⟨by omega, by omega⟩
    have inv1 : DecInv sunk (out ++ pushed ++ bytes) { d1 with state := BV.norm 8 next } := by
      rcases decWf_state_DecInvRun inv.1 with st | st | st | st | st
      · exact (decInv_tagBit inv st range bufFits hstep).1
      · exact (decInv_yieldLiteral inv st range bufFits hstep).1
      · exact (decInv_indexLsb inv st range bufFits hstep).1
      · exact (decInv_countLsb inv st range bufFits hstep).1
      · exact (decInv_yieldBackref inv st range bufFits hstep).1
    rw [List.append_assoc] at inv1
    exact ih inv1 (Int.le_of_lt (below inv1))

theorem ult_32_DecInvSink {size : Int} (fits : FitsSize size) :
    BV.relation 64 .ult 32 size = decide (32 < size) := by
  obtain ⟨low, high⟩ := fits
  simp only [bvx_ult, Int.reducePow, decide_eq_decide]; omega

theorem add16_zero_DecInvSink {n : Int} (low : 0 ≤ n) (high : n ≤ 32) :
    BV.binaryTotal 16 .add 0 n = n := by
  simp only [bvx_add, Int.reducePow]; omega

theorem map_norm8_DecInvSink {values : List Int} (bytes : ByteString values) :
    values.map (BV.norm 8) = values := by
  rw [List.map_congr_left (g := id) fun value mem => by
    obtain ⟨low, high⟩ := bytes value mem
    simp only [bvx_norm, Int.reducePow, id]
    omega]
  simp

theorem decInv_sink {sunk out source : List Int} {d : Dec} {size : Int}
    (inv : DecInv sunk out d) (empty : d.inputSize = 0) (bytes : ByteString source)
    (length : (source.length : Int) = size) (positive : 1 ≤ size) (fits : FitsSize size) :
    let step := DecoderModel.sink d source size
    step.1 = Decoder.SINK_OK ∧ 1 ≤ step.2.2 ∧ step.2.2 ≤ size ∧
      DecInv (sunk ++ source.take step.2.2.toNat) out step.2.1 := by
  obtain ⟨wf, sunkBytes, outBytes, window, read, symbols, consumed, sunkSplit, stream, valid,
    phase⟩ := inv
  have index : d.inputIndex = 0 := wf.2.2.2.2.2.2.1 empty
  have rem : BV.binaryTotal 64 .sub 32 0 = 32 := by decide
  have notFull : BV.relation 64 .eq 32 0 = false := by decide
  obtain ⟨n, n_def⟩ : ∃ n : Int, n = if 32 < size then 32 else size := ⟨_, rfl⟩
  have nLow : 1 ≤ n := by rw [n_def]; split <;> omega
  have nHigh : n ≤ 32 := by rw [n_def]; split <;> omega
  have nSize : n ≤ size := by rw [n_def]; split <;> omega
  have takeBytes : ByteString (source.take n.toNat) :=
    fun value mem => bytes value (List.mem_of_mem_take mem)
  have takeLength : (source.take n.toNat).length = n.toNat := by
    rw [List.length_take]; omega
  have step : DecoderModel.sink d source size =
      (Decoder.SINK_OK,
        { d with input := writeBlock d.input 0 (source.take n.toNat), inputSize := n }, n) := by
    simp only [DecoderModel.sink, empty, rem, notFull, ult_32_DecInvSink fits, decide_eq_true_eq,
      ← n_def, add16_zero_DecInvSink (by omega : 0 ≤ n) nHigh, map_norm8_DecInvSink takeBytes, Bool.false_eq_true,
      if_false]
  rw [step]
  dsimp only
  have written : writeBlock d.input 0 (source.take n.toNat) =
      source.take n.toNat ++ d.input.drop n.toNat := by
    simp [writeBlock, takeLength]
  obtain ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh, _, _,
    rest⟩ := wf
  have oldUnread : (decUnread d) = [] := by simp [decUnread, empty, index]
  refine ⟨rfl, nLow, nSize, ⟨?_, windowLength, ?_, windowBytes,
    show 0 ≤ n by omega, nHigh, fun zero => absurd (show n = 0 from zero) (by omega),
    fun _ => show 0 ≤ d.inputIndex ∧ d.inputIndex < n by omega, rest⟩, ?_, outBytes, window, read,
    symbols, consumed, ?_, stream, valid, phase⟩
  · rw [written, List.length_append, takeLength, List.length_drop]; omega
  · rw [written]
    intro value mem
    rcases List.mem_append.mp mem with mem | mem
    · exact takeBytes value mem
    · exact inputBytes value (List.mem_of_mem_drop mem)
  · intro value mem
    rcases List.mem_append.mp mem with mem | mem
    · exact sunkBytes value mem
    · exact takeBytes value mem
  · rw [sunkSplit, oldUnread]
    simp only [decUnread, index, written, Int.sub_zero, Int.toNat_zero, List.drop_zero]
    rw [List.take_left' takeLength, List.append_nil]

/-- A nonempty input buffer holds an unread byte, so at least 8 bits are available. -/
theorem avail_length_of_inputSize_DecStuckFinish {d : Dec} (wf : DecWf d) (nonempty : d.inputSize ≠ 0) :
    8 ≤ (decAvail d).length := by
  obtain ⟨inputLength, -, -, -, -, sizeLe, -, indexIn, -⟩ := wf
  obtain ⟨indexLow, indexHigh⟩ := indexIn nonempty
  have unreadNe : (decUnread d) ≠ [] := by
    unfold decUnread
    intro h
    rw [List.take_eq_nil_iff, List.drop_eq_nil_iff] at h
    omega
  obtain ⟨byte, rest, unreadEq⟩ := List.exists_cons_of_ne_nil unreadNe
  simp [decAvail, unreadEq, streamBits, byteBits]
  omega

theorem decStuck_finish {d : Dec} (wf : DecWf d) (stuck : DecStuck d) :
    d.inputSize = 0 ∧ DecoderModel.finish d = Decoder.FINISH_DONE := by
  have empty : d.inputSize = 0 := by
    refine Classical.byContradiction fun nonempty => ?_
    have := avail_length_of_inputSize_DecStuckFinish wf nonempty
    unfold DecStuck at stuck
    omega
  refine ⟨empty, ?_⟩
  unfold DecoderModel.finish
  rw [if_pos (by unfold DecStuck at stuck; omega), if_pos empty]

end DecFactsSection
section EncFactsSection
open HS.Format LHL.Bench.Clib.Heatshrink.IntermediateSpecs.EncoderModel

/-- The number of bits already placed in `current_byte`: those above
`bit_index`. -/
def encBitsFilled (bitIndex : Int) : Nat := 7 - Nat.log2 bitIndex.toNat

/-- The bits already placed in `current_byte`, in order. -/
def encPendingBits (e : Enc) : List Bool :=
  (byteBits e.currentByte).take (encBitsFilled e.bitIndex)

/-- The state-dependent part of `EncInv`, with `written` the bits pushed
(`out`, then the pending bits of `current_byte`), and `position` the input
encoded by whole symbols. -/
def EncPhase (e : Enc) (input out : List Int) (base : Nat) (symbols : List Symbol) : Prop :=
  let position := base + e.matchScanIndex.toNat
  let written := streamBits out ++ (encPendingBits e)
  let distance := e.matchPos.toNat
  let length := e.matchLength.toNat
  ((e.state = Encoder.NOT_FULL ∨ e.state = Encoder.FILLED ∨ e.state = Encoder.SEARCH ∨
      e.state = Encoder.SAVE_BACKLOG ∨ e.state = Encoder.FLUSH_BITS) ∧
    e.matchLength = 0 ∧ written = symbolsBits symbols ∧ expand symbols = input.take position) ∨
  (e.state = Encoder.YIELD_TAG_BIT ∧ e.matchLength = 0 ∧ 1 ≤ e.matchScanIndex ∧
    written = symbolsBits symbols ∧ expand symbols = input.take (position - 1)) ∨
  (e.state = Encoder.YIELD_TAG_BIT ∧ 1 ≤ e.matchLength ∧ MatchAt input position distance length ∧
    written = symbolsBits symbols ∧ expand symbols = input.take position) ∨
  (e.state = Encoder.YIELD_LITERAL ∧ e.matchLength = 0 ∧ 1 ≤ e.matchScanIndex ∧
    written = symbolsBits symbols ++ [true] ∧ expand symbols = input.take (position - 1)) ∨
  (e.state = Encoder.YIELD_BR_INDEX ∧ 1 ≤ e.matchLength ∧
    MatchAt input position distance length ∧ expand symbols = input.take position ∧
    ((e.outgoingBitsCount = 8 ∧ e.outgoingBits = e.matchPos - 1 ∧
        written = symbolsBits symbols ++ [false]) ∨
      (e.outgoingBitsCount = 0 ∧
        written = symbolsBits symbols ++ false :: natBits 8 (distance - 1)))) ∨
  (e.state = Encoder.YIELD_BR_LENGTH ∧ 1 ≤ e.matchLength ∧
    MatchAt input position distance length ∧ expand symbols = input.take position ∧
    ((e.outgoingBitsCount = 4 ∧ e.outgoingBits = e.matchLength - 1 ∧
        written = symbolsBits symbols ++ false :: natBits 8 (distance - 1)) ∨
      (e.outgoingBitsCount = 0 ∧
        written = symbolsBits (symbols ++ [.backref distance length])))) ∨
  (e.state = Encoder.DONE ∧ expand symbols = input.take position ∧
    ∃ padding : List Bool, streamBits out = symbolsBits symbols ++ padding ∧
      padding.length < 8 ∧ ∀ bit ∈ padding, bit = false)

/-- The finishing flag: set, the encoder neither waits for input nor saves its
backlog; flushing and done only when finishing, with all the input encoded. -/
def EncFlags (e : Enc) : Prop :=
  (e.flags = 1 → e.state ≠ Encoder.NOT_FULL ∧ e.state ≠ Encoder.SAVE_BACKLOG) ∧
    (e.state = Encoder.FLUSH_BITS ∨ e.state = Encoder.DONE →
      e.flags = 1 ∧ e.matchScanIndex = e.inputSize)

/-- The encoder invariant: fed `input`, having pushed `out`, with `base` bytes
shifted out of its buffer, `e` has encoded a prefix of `input` into a prefix of
a stream of it. -/
def EncInv (input out : List Int) (base : Nat) (e : Enc) : Prop :=
  EncWf e ∧ ByteString input ∧ ByteString out ∧ BufferHolds e input base ∧ EncFlags e ∧
    ∃ symbols, EncSymbols symbols ∧ EncPhase e input out base symbols

theorem shl_one_PushBitsSpec {i : Nat} (hi : i < 8) : BV.binaryTotal 32 .shl 1 i = 2 ^ i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | decide | omega

theorem and_two_pow_ne_zero_PushBitsSpec (n i : Nat) : n &&& 2 ^ i ≠ 0 ↔ n.testBit i = true := by
  constructor
  · intro nonzero
    obtain ⟨k, set⟩ := Nat.exists_testBit_of_ne_zero nonzero
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq] at set
    obtain ⟨bit, rfl⟩ := set
    exact bit
  · intro bit zero
    have := congrArg (fun m => m.testBit i) zero
    simp [Nat.testBit_and, bit] at this

/-- The loop's test reads bit `i` of `bits`. -/
theorem bitTest_iff_PushBitsSpec {bits : Int} (bitsRange : 0 ≤ bits ∧ bits < 256) {i : Nat} (hi : i < 8) :
    BV.binaryTotal 32 .and bits (BV.binaryTotal 32 .shl 1 i) ≠ 0 ↔ bits.toNat.testBit i = true := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, bits = n := ⟨bits.toNat, by omega⟩
  have below : n < 2 ^ 32 := by omega
  have powBelow : 2 ^ i < 4294967296 := Nat.pow_lt_pow_right (by decide) (by omega : i < 32)
  have powInt : ((2 : Int) ^ i % 4294967296).toNat = 2 ^ i := by
    rw [show (2 : Int) ^ i = ((2 ^ i : Nat) : Int) by simp]
    generalize 2 ^ i = power at powBelow ⊢
    omega
  rw [shl_one_PushBitsSpec hi, bvx_and]
  have hn : ((n : Int) % 2 ^ 32).toNat = n := by omega
  rw [hn, show (2 : Int) ^ 32 = 4294967296 from rfl, powInt]
  have := and_two_pow_ne_zero_PushBitsSpec n i
  constructor
  · intro h; exact this.1 (fun h0 => h (by rw [h0]; rfl))
  · intro h h0; exact this.2 h (by exact_mod_cast h0)

theorem or_byte_PushBitsSpec {n m : Nat} (nBelow : n < 256) (mBelow : m < 256) :
    BV.binaryTotal 8 .or n m = ((n ||| m : Nat) : Int) := by
  rw [bvx_or]
  have hn : ((n : Int) % 2 ^ 8).toNat = n := by omega
  have hm : ((m : Int) % 2 ^ 8).toNat = m := by omega
  rw [hn, hm]

/-- Shifting the bit index right: the next bit down, or 0 past the last one. -/
theorem lshr_pow_PushBitsSpec {shift : Nat} (below : shift < 8) :
    BV.binaryTotal 8 .lshr ((2 ^ shift : Nat) : Int) 1 =
      if shift = 0 then 0 else ((2 ^ (shift - 1) : Nat) : Int) := by
  rcases shift with _ | _ | _ | _ | _ | _ | _ | _ | shift
  all_goals first | decide | omega

theorem filled_pow_PushBitsSpec {shift : Nat} (below : shift < 8) :
    encBitsFilled ((2 ^ shift : Nat) : Int) = 7 - shift := by
  rcases shift with _ | _ | _ | _ | _ | _ | _ | _ | shift
  all_goals first | decide | omega

/-- Setting bit `shift` (and nothing above it) adds one bit to the bits above it. -/
theorem take_byteBits_PushBitsSpec {n m shift : Nat} (below : shift < 8)
    (high : ∀ k, shift < k → m.testBit k = n.testBit k) :
    (byteBits (m : Int)).take (8 - shift) =
      (byteBits (n : Int)).take (7 - shift) ++ [m.testBit shift] := by
  rcases shift with _ | _ | _ | _ | _ | _ | _ | _ | shift
  all_goals first | omega | simp [byteBits, high]

/-- The bits filled in a partial byte, `encPendingBits` on its two fields. -/
def pend_PushBitsSpec (current bitIndex : Int) : List Bool :=
  (byteBits current).take (encBitsFilled bitIndex)

/-- What `EncWf` says of the partial byte. -/
def LoopWf_PushBitsSpec (current bitIndex : Int) : Prop :=
  0 ≤ current ∧ current < 256 ∧ EncBitIndex bitIndex ∧ current % (2 * bitIndex) = 0

/-- One pass places bit `i` of `bits` after the filled bits; when the bit index runs out,
the byte is full and pushed. -/
theorem pass_spec_PushBitsSpec {bits current bitIndex : Int} {i : Nat}
    (bitsRange : 0 ≤ bits ∧ bits < 256) (hi : i < 8) (wf : LoopWf_PushBitsSpec current bitIndex) :
    let current' := if BV.binaryTotal 32 .and bits (BV.binaryTotal 32 .shl 1 i) ≠ 0 then
        BV.binaryTotal 8 .or current bitIndex else current
    let bitIndex' := BV.binaryTotal 8 .lshr bitIndex 1
    0 ≤ current' ∧ current' < 256 ∧
      (bitIndex' = 0 → byteBits current' = pend_PushBitsSpec current bitIndex ++ [bits.toNat.testBit i]) ∧
      (bitIndex' ≠ 0 → LoopWf_PushBitsSpec current' bitIndex' ∧
        pend_PushBitsSpec current' bitIndex' = pend_PushBitsSpec current bitIndex ++ [bits.toNat.testBit i]) := by
  obtain ⟨low, high, ⟨shift, shiftBelow, rfl⟩, aligned⟩ := wf
  obtain ⟨n, rfl⟩ : ∃ n : Nat, current = n := ⟨current.toNat, by omega⟩
  have nBelow : n < 256 := by omega
  have powBelow : 2 ^ shift < 256 := Nat.pow_lt_pow_right (by decide) shiftBelow
  have powCast : (2 : Int) ^ shift = ((2 ^ shift : Nat) : Int) := by simp
  have alignedNat : n % 2 ^ (shift + 1) = 0 := by
    rw [powCast, show (2 : Int) * ((2 ^ shift : Nat) : Int) = ((2 ^ (shift + 1) : Nat) : Int) by
      simp [Nat.pow_succ, Int.mul_comm]] at aligned
    exact_mod_cast aligned
  have clear : ∀ k, k ≤ shift → n.testBit k = false := by
    intro k below
    have bit := Nat.testBit_mod_two_pow n (shift + 1) k
    simp [alignedNat] at bit
    exact bit (by omega)
  simp only [bitTest_iff_PushBitsSpec bitsRange hi, powCast, or_byte_PushBitsSpec nBelow powBelow]
  generalize bits.toNat.testBit i = bit
  obtain ⟨m, current', mBelow, mBits⟩ : ∃ m : Nat,
      (if bit = true then ((n ||| 2 ^ shift : Nat) : Int) else n) = m ∧ m < 256 ∧
        ∀ k, m.testBit k = (n.testBit k || (bit && decide (shift = k))) := by
    cases bit
    · exact ⟨n, by simp, nBelow, by simp⟩
    · refine ⟨n ||| 2 ^ shift, by simp,
        Nat.or_lt_two_pow (show n < 2 ^ 8 from nBelow) (show 2 ^ shift < 2 ^ 8 from powBelow), ?_⟩
      intro k
      simp [Nat.testBit_or, Nat.testBit_two_pow]
  have high : ∀ k, shift < k → m.testBit k = n.testBit k := by
    intro k above
    simp [mBits, show decide (shift = k) = false by simp; omega]
  have low : m.testBit shift = bit := by simp [mBits, clear shift (Nat.le_refl _)]
  have filled := take_byteBits_PushBitsSpec shiftBelow high
  rw [current', lshr_pow_PushBitsSpec shiftBelow]
  refine ⟨by omega, by omega, ?_⟩
  rcases shift with _ | shift
  · simp only [if_true]
    refine ⟨fun _ => ?_, fun nonzero => absurd rfl nonzero⟩
    rw [pend_PushBitsSpec, filled_pow_PushBitsSpec shiftBelow, ← low, ← filled, List.take_of_length_le (by simp [byteBits])]
  · have powPos : 0 < 2 ^ shift := Nat.two_pow_pos shift
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    refine ⟨fun zero => by omega, fun _ => ⟨⟨by omega, by omega, ⟨shift, by omega, by simp⟩, ?_⟩, ?_⟩⟩
    · have mAligned : m % 2 ^ (shift + 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases below : k < shift + 1
        · simp [below, mBits, clear k (by omega), show decide (shift + 1 = k) = false by simp; omega]
        · simp [below]
      rw [show (2 : Int) * ((2 ^ shift : Nat) : Int) = ((2 ^ (shift + 1) : Nat) : Int) by
        simp [Nat.pow_succ, Int.mul_comm]]
      exact_mod_cast mAligned
    · simp only [pend_PushBitsSpec, filled_pow_PushBitsSpec shiftBelow, filled_pow_PushBitsSpec (by omega : shift < 8)]
      rw [low] at filled
      simpa [show 8 - (shift + 1) = 7 - shift by omega] using filled

theorem streamBits_length_PushBitsSpec (bytes : List Int) : (streamBits bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
      simp only [streamBits, List.flatMap_cons, List.length_append] at ih ⊢
      simp [byteBits, ih]
      omega

theorem pend_length_PushBitsSpec (current bitIndex : Int) : (pend_PushBitsSpec current bitIndex).length ≤ 7 := by
  simp only [pend_PushBitsSpec, encBitsFilled, List.length_take]
  omega

theorem natBits_succ_PushBitsSpec (width value : Nat) :
    natBits (width + 1) value = value.testBit width :: natBits width value := by
  simp [natBits, List.range_succ]

theorem loopWf_reset_PushBitsSpec : LoopWf_PushBitsSpec 0 128 := ⟨by decide, by decide, ⟨7, by decide, by decide⟩, by decide⟩

/-- `count` passes append the low `count` bits of `bits`, most significant first, to the
bits pushed and filled. -/
theorem loop_spec_PushBitsSpec {bits : Int} (bitsRange : 0 ≤ bits ∧ bits < 256) :
    ∀ (count : Nat) (current bitIndex : Int) (pushed : List Int), count ≤ 8 →
      LoopWf_PushBitsSpec current bitIndex →
      let result := pushBitsLoop bits count current bitIndex pushed
      ∃ emitted : List Int, result.2.2 = pushed ++ emitted ∧ ByteString emitted ∧
        streamBits emitted ++ pend_PushBitsSpec result.1 result.2.1 =
          pend_PushBitsSpec current bitIndex ++ natBits count bits.toNat ∧
        LoopWf_PushBitsSpec result.1 result.2.1
  | 0, current, bitIndex, pushed, _, wf =>
      ⟨[], by simp [pushBitsLoop], by simp [ByteString],
        by simp [pushBitsLoop, natBits, streamBits], wf⟩
  | count + 1, current, bitIndex, pushed, below, wf => by
      obtain ⟨low, high, zeroCase, nonzeroCase⟩ := pass_spec_PushBitsSpec bitsRange (i := count) (by omega) wf
      simp only [pushBitsLoop]
      split
      · rename_i zero
        obtain ⟨emitted, pushedEq, bytes, bitsEq, wf'⟩ :=
          loop_spec_PushBitsSpec bitsRange count 0 128 _ (by omega) loopWf_reset_PushBitsSpec
        refine ⟨_ :: emitted, by rw [pushedEq, List.append_assoc, List.singleton_append], ?_, ?_, wf'⟩
        · intro value member
          rcases List.mem_cons.1 member with rfl | rest
          · exact ⟨low, high⟩
          · exact bytes value rest
        · have reset : pend_PushBitsSpec 0 128 = [] := by decide
          rw [reset, List.nil_append] at bitsEq
          simp only [streamBits, List.flatMap_cons] at bitsEq ⊢
          rw [List.append_assoc, bitsEq, zeroCase zero, natBits_succ_PushBitsSpec, List.append_assoc]
          rfl
      · rename_i nonzero
        obtain ⟨wf', pendEq⟩ := nonzeroCase nonzero
        obtain ⟨emitted, pushedEq, bytes, bitsEq, wf''⟩ :=
          loop_spec_PushBitsSpec bitsRange count _ _ pushed (by omega) wf'
        refine ⟨emitted, pushedEq, bytes, ?_, wf''⟩
        rw [bitsEq, pendEq, natBits_succ_PushBitsSpec, List.append_assoc]
        rfl

theorem pushBits_spec {e : Enc} {count bits : Int} (wf : EncWf e)
    (countRange : 0 ≤ count ∧ count ≤ 8) (bitsRange : 0 ≤ bits ∧ bits < 256) :
    let step := pushBits e count bits
    streamBits step.2 ++ (encPendingBits step.1) = (encPendingBits e) ++ natBits count.toNat bits.toNat ∧
      step.2.length ≤ 1 ∧ ByteString step.2 ∧
      step.1 = { e with currentByte := step.1.currentByte, bitIndex := step.1.bitIndex } ∧
      EncWf step.1 := by
  obtain ⟨indexLength, bufferLength, bufferBytes, inputLow, inputHigh, scanLow, matchLow, matchHigh,
    scanBound, outgoingLow, outgoingHigh, countLow, countHigh, flags, stateLow, stateHigh,
    currentLow, currentHigh, bitIndex, aligned, indexSound⟩ := wf
  unfold pushBits
  split
  · rename_i whole
    obtain ⟨rfl, emptyByte⟩ := whole
    have empty : (encPendingBits e) = [] := by
      simp only [encPendingBits, emptyByte, show encBitsFilled 0x80 = 0 from rfl, List.take_zero]
    refine ⟨?_, by simp, ?_, rfl, ⟨indexLength, bufferLength, bufferBytes, inputLow, inputHigh,
      scanLow, matchLow, matchHigh, scanBound, outgoingLow, outgoingHigh, countLow, countHigh,
      flags, stateLow, stateHigh, currentLow, currentHigh, bitIndex, aligned, indexSound⟩⟩
    · simp [empty, streamBits, byteBits_natBits bitsRange.1 bitsRange.2]
    · intro value member
      simp at member
      subst member
      exact bitsRange
  · obtain ⟨emitted, pushedEq, bytes, bitsEq, current', currentHigh', bitIndex', aligned'⟩ :=
      loop_spec_PushBitsSpec bitsRange count.toNat e.currentByte e.bitIndex [] (by omega)
        ⟨currentLow, currentHigh, bitIndex, aligned⟩
    generalize pushBitsLoop bits count.toNat e.currentByte e.bitIndex [] = result at *
    obtain ⟨current, bitIndex, pushed⟩ := result
    dsimp only at pushedEq bitsEq current' currentHigh' bitIndex' aligned' ⊢
    simp only [List.nil_append] at pushedEq
    subst pushedEq
    have lengths := congrArg List.length bitsEq
    simp only [List.length_append, streamBits_length_PushBitsSpec, natBits_length] at lengths
    have := pend_length_PushBitsSpec current bitIndex
    have := pend_length_PushBitsSpec e.currentByte e.bitIndex
    refine ⟨bitsEq, by omega, bytes, rfl, ⟨indexLength, bufferLength, bufferBytes, inputLow,
      inputHigh, scanLow, matchLow, matchHigh, scanBound, outgoingLow, outgoingHigh, countLow,
      countHigh, flags, stateLow, stateHigh, current', currentHigh', bitIndex', aligned',
      indexSound⟩⟩

theorem norm_range_EncAdvanceWf (width : Nat) (value : Int) :
    0 ≤ BV.norm width value ∧ BV.norm width value < 2 ^ width := by
  exact bvx_norm_range width value

theorem binaryTotal_range_EncAdvanceWf (width : Nat) (op : BvBinOp) (left right : Int) :
    0 ≤ BV.binaryTotal width op left right ∧ BV.binaryTotal width op left right < 2 ^ width := by
  exact bvx_range width op left right

theorem norm8_eq_EncAdvanceWf {value : Int} (low : 0 ≤ value) (high : value < 256) :
    BV.norm 8 value = value := by
  simp only [bvx_norm, Int.reducePow]; omega

theorem norm16_eq_EncAdvanceWf {value : Int} (low : 0 ≤ value) (high : value < 65536) :
    BV.norm 16 value = value := by
  simp only [bvx_norm, Int.reducePow]; omega

theorem add16_eq_EncAdvanceWf {left right : Int} (leftLow : 0 ≤ left) (rightLow : 0 ≤ right)
    (fits : left + right < 65536) : BV.binaryTotal 16 .add left right = left + right := by
  simp only [bvx_add, Int.reducePow]; omega

theorem sub16_eq_EncAdvanceWf {left right : Int} (rightLow : 0 ≤ right) (le : right ≤ left)
    (fits : left < 65536) : BV.binaryTotal 16 .sub left right = left - right := by
  simp only [bvx_sub, Int.reducePow]; omega

theorem sub8_eq_EncAdvanceWf {left right : Int} (rightLow : 0 ≤ right) (le : right ≤ left)
    (fits : left < 256) : BV.binaryTotal 8 .sub left right = left - right := by
  simp only [bvx_sub, Int.reducePow]; omega

theorem sub64_eq_EncAdvanceWf {left right : Int} (rightLow : 0 ≤ right) (le : right ≤ left)
    (fits : left < 18446744073709551616) :
    BV.binaryTotal 64 .sub left right = left - right := by
  simp only [bvx_sub, Int.reducePow]; omega

/-- The room test of the yield states: a full buffer never passes it. -/
theorem below_of_ult_EncAdvanceWf {count bufSize : Int} (le : count ≤ bufSize)
    (room : BV.relation 64 .ult count bufSize = true) : count < bufSize := by
  simp only [bvx_ult, Int.reducePow, decide_eq_true_eq] at room
  omega

theorem norm8_range_EncAdvanceWf (value : Int) : 0 ≤ BV.norm 8 value ∧ BV.norm 8 value < 256 := by
  simpa using norm_range_EncAdvanceWf 8 value

theorem binaryTotal16_range_EncAdvanceWf (op : BvBinOp) (left right : Int) :
    0 ≤ BV.binaryTotal 16 op left right ∧ BV.binaryTotal 16 op left right < 65536 := by
  simpa using binaryTotal_range_EncAdvanceWf 16 op left right

/-- `EncWf` without its conditions on `state`, which a pass overwrites. -/
def WfCore_EncAdvanceWf (e : Enc) : Prop :=
  e.index.length = 512 ∧ e.buffer.length = 512 ∧ ByteString e.buffer ∧
    0 ≤ e.inputSize ∧ e.inputSize ≤ 256 ∧
    0 ≤ e.matchScanIndex ∧ 0 ≤ e.matchLength ∧ e.matchLength ≤ 16 ∧
    e.matchScanIndex + e.matchLength ≤ e.inputSize ∧
    0 ≤ e.outgoingBits ∧ e.outgoingBits < 65536 ∧
    0 ≤ e.outgoingBitsCount ∧ e.outgoingBitsCount ≤ 8 ∧
    (e.flags = 0 ∨ e.flags = 1) ∧
    0 ≤ e.currentByte ∧ e.currentByte < 256 ∧ EncBitIndex e.bitIndex ∧
    e.currentByte % (2 * e.bitIndex) = 0

theorem encWfCore_EncAdvanceWf {e : Enc} (wf : EncWf e) : WfCore_EncAdvanceWf e := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countLow, countHigh, flags, _, _, byteLow, byteHigh, single,
    aligned, _⟩ := wf
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countLow, countHigh, flags, byteLow, byteHigh, single, aligned⟩

theorem encWfSound_EncAdvanceWf {e : Enc} (wf : EncWf e)
    (searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH) : IndexSound e :=
  wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 searching

theorem encWf_of_core_EncAdvanceWf {x : Enc} (core : WfCore_EncAdvanceWf x)
    (stateRange : 0 ≤ x.state ∧ x.state ≤ 9)
    (sound : Encoder.SEARCH ≤ x.state ∧ x.state ≤ Encoder.YIELD_BR_LENGTH → IndexSound x) :
    EncWf x := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countLow, countHigh, flags, byteLow, byteHigh, single,
    aligned⟩ := core
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countLow, countHigh, flags, stateRange.1, stateRange.2, byteLow,
    byteHigh, single, aligned, sound⟩

/-- Storing a state number keeps the encoder well formed, the index sound if the
state searches. -/
theorem encWf_store_EncAdvanceWf {x : Enc} {next : Int} (core : WfCore_EncAdvanceWf x)
    (nextRange : 0 ≤ next ∧ next ≤ 9)
    (sound : Encoder.SEARCH ≤ next ∧ next ≤ Encoder.YIELD_BR_LENGTH → IndexSound x) :
    EncWf { x with state := BV.norm 8 next } := by
  have stored : BV.norm 8 next = next := norm8_eq_EncAdvanceWf nextRange.1 (by omega)
  apply encWf_of_core_EncAdvanceWf (x := { x with state := BV.norm 8 next }) core
  · show 0 ≤ BV.norm 8 next ∧ BV.norm 8 next ≤ 9
    rw [stored]
    exact nextRange
  · show Encoder.SEARCH ≤ BV.norm 8 next ∧ BV.norm 8 next ≤ Encoder.YIELD_BR_LENGTH → IndexSound x
    rw [stored]
    exact sound

/-- New outgoing bits keep the encoder well formed. -/
theorem wfCore_outgoing_EncAdvanceWf {x : Enc} (core : WfCore_EncAdvanceWf x) {bits count : Int}
    (bitsRange : 0 ≤ bits ∧ bits < 65536) (countRange : 0 ≤ count ∧ count ≤ 8) :
    WfCore_EncAdvanceWf { x with outgoingBits := bits, outgoingBitsCount := count } := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, _, _, _, _, rest⟩ := core
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsRange.1, bitsRange.2, countRange.1, countRange.2, rest⟩

/-- A new scan position and match length inside the input keep the encoder well
formed. -/
theorem wfCore_scan_EncAdvanceWf {x : Enc} (core : WfCore_EncAdvanceWf x) {scan length position : Int}
    (scanLow : 0 ≤ scan) (lengthRange : 0 ≤ length ∧ length ≤ 16)
    (scanEnd : scan + length ≤ x.inputSize) :
    WfCore_EncAdvanceWf { x with matchScanIndex := scan, matchLength := length, matchPos := position } := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, _, _, _, _, rest⟩ := core
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthRange.1,
    lengthRange.2, scanEnd, rest⟩

/-- A new outgoing bit count keeps the encoder well formed. -/
theorem encWf_count_EncAdvanceWf {x : Enc} (wf : EncWf x) {count : Int}
    (countRange : 0 ≤ count ∧ count ≤ 8) : EncWf { x with outgoingBitsCount := count } := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, _, _, rest⟩ := wf
  exact ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, bitsLow, bitsHigh, countRange.1, countRange.2, rest⟩

theorem byteString_writeBlock_EncAdvanceWf {contents cells : List Int} (old : ByteString contents)
    (new : ByteString cells) (base : Int) : ByteString (writeBlock contents base cells) := by
  intro value member
  simp only [writeBlock, List.mem_append] at member
  rcases member with (kept | written) | kept
  · exact old value (List.mem_of_mem_take kept)
  · exact new value written
  · exact old value (List.mem_of_mem_drop kept)

theorem norm8_getD_EncAdvanceWf {values : List Int} (bytes : ByteString values) (position : Nat) :
    BV.norm 8 (values.getD position 0) = values.getD position 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases entry : values[position]? with
  | none => rfl
  | some value =>
      have byte := bytes value (List.mem_of_getElem? entry)
      exact norm8_eq_EncAdvanceWf byte.1 byte.2

/-- `prevOccurrence` points back to the same byte, or ends the chain. -/
theorem prevOccurrence_sound_EncAdvanceWf {buffer : List Int} (bytes : ByteString buffer)
    (position : Nat) :
    prevOccurrence buffer position = 0xFFFF ∨
      (0 ≤ prevOccurrence buffer position ∧ prevOccurrence buffer position < position ∧
        buffer.getD (prevOccurrence buffer position).toNat 0 = buffer.getD position 0) := by
  unfold prevOccurrence
  dsimp only
  split
  · rename_i earlier found
    have member := List.mem_of_find?_eq_some found
    have same := List.find?_some found
    simp only [List.mem_reverse, List.mem_range] at member
    simp only [decide_eq_true_eq, norm8_getD_EncAdvanceWf bytes] at same
    right
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
    exact ⟨by omega, by omega, same⟩
  · left
    rfl

theorem doIndexing_wf_EncAdvanceWf {e : Enc} (core : WfCore_EncAdvanceWf e) :
    WfCore_EncAdvanceWf (doIndexing e) ∧ IndexSound (doIndexing e) := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, rest⟩ := core
  have indexEnd : BV.binaryTotal 16 .add 256 e.inputSize = 256 + e.inputSize :=
    add16_eq_EncAdvanceWf (by decide) sizeLow (by omega)
  refine ⟨⟨?_, bufferLength, bytes, sizeLow, sizeHigh, rest⟩, ?_⟩
  · simp only [doIndexing, indexEnd, writeBlock]
    simp
    omega
  · intro position below
    change (position : Int) < 256 + e.inputSize at below
    have entry : (doIndexing e).index.getD position 0 = prevOccurrence e.buffer position := by
      simp only [doIndexing, indexEnd, writeBlock]
      rw [List.getD_eq_getElem?_getD]
      simp only [Int.toNat_zero, List.take_zero, List.nil_append]
      have inside : position < (256 + e.inputSize).toNat := by omega
      rw [List.getElem?_append_left (by simpa using inside)]
      simp [List.getElem?_range inside]
    rw [entry]
    exact prevOccurrence_sound_EncAdvanceWf bytes position

theorem saveBacklog_wf_EncAdvanceWf {e : Enc} (core : WfCore_EncAdvanceWf e) : WfCore_EncAdvanceWf (saveBacklog e) := by
  obtain ⟨indexLength, bufferLength, bytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanEnd, rest⟩ := core
  have remEq : BV.binaryTotal 16 .sub 256 e.matchScanIndex = 256 - e.matchScanIndex :=
    sub16_eq_EncAdvanceWf scanLow (by omega) (by decide)
  have fromEq : BV.binaryTotal 64 .sub 256 (256 - e.matchScanIndex) = e.matchScanIndex := by
    rw [sub64_eq_EncAdvanceWf (by omega) (by omega) (by decide)]
    omega
  have shiftEq : BV.binaryTotal 16 .add 256 (256 - e.matchScanIndex) = 512 - e.matchScanIndex := by
    rw [add16_eq_EncAdvanceWf (by decide) (by omega) (by omega)]
    omega
  have sizeEq : BV.binaryTotal 16 .sub e.inputSize e.matchScanIndex =
      e.inputSize - e.matchScanIndex := sub16_eq_EncAdvanceWf scanLow (by omega) (by omega)
  simp only [saveBacklog, remEq, fromEq, shiftEq, sizeEq]
  refine ⟨indexLength, ?_, ?_, ?_, ?_, Int.le_refl 0, lengthLow, lengthHigh, ?_, rest⟩
  · simp only [writeBlock]
    simp
    omega
  · refine byteString_writeBlock_EncAdvanceWf bytes ?_ 0
    intro value member
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 member
    exact norm8_range_EncAdvanceWf _
  · show 0 ≤ e.inputSize - e.matchScanIndex
    omega
  · show e.inputSize - e.matchScanIndex ≤ 256
    omega
  · show 0 + e.matchLength ≤ e.inputSize - e.matchScanIndex
    omega

theorem pushBits_wf_EncAdvanceWf {e : Enc} {count bits : Int} (wf : EncWf e)
    (countRange : 0 ≤ count ∧ count ≤ 8) (bitsRange : 0 ≤ bits ∧ bits < 256) :
    let step := pushBits e count bits
    EncWf step.1 ∧ step.1.state = e.state ∧ step.1.flags = e.flags ∧
      step.1.outgoingBitsCount = e.outgoingBitsCount ∧ step.2.length ≤ 1 ∧ ByteString step.2 := by
  obtain ⟨_, length, bytes, frame, stepWf⟩ := pushBits_spec wf countRange bitsRange
  have state := congrArg Enc.state frame
  have flags := congrArg Enc.flags frame
  have sameCount := congrArg Enc.outgoingBitsCount frame
  exact ⟨stepWf, state, flags, sameCount, length, bytes⟩

theorem pushLiteralByte_wf_EncAdvanceWf {e : Enc} (wf : EncWf e) :
    let step := pushLiteralByte e
    EncWf step.1 ∧ step.1.state = e.state ∧ step.1.flags = e.flags ∧ step.2.length ≤ 1 ∧
      ByteString step.2 := by
  unfold pushLiteralByte
  obtain ⟨stepWf, state, flags, _, length, bytes⟩ :=
    pushBits_wf_EncAdvanceWf (count := 8) wf (by decide) (norm8_range_EncAdvanceWf _)
  exact ⟨stepWf, state, flags, length, bytes⟩

theorem pushOutgoingBits_wf_EncAdvanceWf {e : Enc} (wf : EncWf e) :
    let result := pushOutgoingBits e
    EncWf result.2.1 ∧ result.2.1.state = e.state ∧ result.2.1.flags = e.flags ∧
      result.2.2.length ≤ 1 ∧ ByteString result.2.2 := by
  have countLow : 0 ≤ e.outgoingBitsCount := (encWfCore_EncAdvanceWf wf).2.2.2.2.2.2.2.2.2.2.2.1
  have countHigh : e.outgoingBitsCount ≤ 8 := (encWfCore_EncAdvanceWf wf).2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold pushOutgoingBits
  simp only [show ¬ 8 < e.outgoingBitsCount by omega, if_false]
  split
  · have pushed := pushBits_wf_EncAdvanceWf wf (count := e.outgoingBitsCount)
      (bits := BV.norm 8 e.outgoingBits) ⟨countLow, countHigh⟩ (norm8_range_EncAdvanceWf _)
    generalize pushBits e e.outgoingBitsCount (BV.norm 8 e.outgoingBits) = step at pushed
    obtain ⟨e', bytes⟩ := step
    obtain ⟨stepWf, state, flags, sameCount, length, bytes⟩ := pushed
    dsimp only at state flags sameCount length bytes ⊢
    refine ⟨?_, state, flags, length, bytes⟩
    rw [sameCount, sub8_eq_EncAdvanceWf countLow (Int.le_refl e.outgoingBitsCount) (by omega), Int.sub_self]
    exact encWf_count_EncAdvanceWf stepWf (by decide)
  · exact ⟨wf, rfl, rfl, by simp, fun _ absurd => by simp at absurd⟩

/-- What a pass gives the poll's loop: the encoder well formed, the bytes within
the room left, the flag untouched. -/
def Passed_EncAdvanceWf (e next : Enc) (count bufSize : Int) (bytes : List Int) : Prop :=
  EncWf next ∧ count + bytes.length ≤ bufSize ∧ ByteString bytes ∧ next.flags = e.flags

theorem noBytes_EncAdvanceWf : ByteString [] := fun _ absurd => by simp at absurd

theorem search_wf_EncAdvanceWf {e : Enc} {found : Option (Int × Int)} (wf : EncWf e)
    (searching : e.state = Encoder.SEARCH) (matched : MatchFound e found) :
    EncWf { (stStepSearch e found).2 with state := BV.norm 8 (stStepSearch e found).1 } ∧
      (stStepSearch e found).2.flags = e.flags := by
  have core := encWfCore_EncAdvanceWf wf
  obtain ⟨_, _, _, _, _, scanLow, lengthLow, _, scanEnd, _⟩ := id core
  have sound : IndexSound e := encWfSound_EncAdvanceWf wf (by rw [searching]; decide)
  unfold stStepSearch
  dsimp only
  generalize BV.binaryTotal 8 .and e.flags Encoder.FLAG_IS_FINISHING = finishing
  generalize limitEq : (if finishing ≠ 0 then (1 : Int) else 16) = limit
  have limitLow : 1 ≤ limit := by
    split at limitEq <;> omega
  split
  · split
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.FLUSH_BITS) core (by decide)
        (fun outside => absurd outside (by decide)), rfl⟩
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.SAVE_BACKLOG) core (by decide)
        (fun outside => absurd outside (by decide)), rfl⟩
  · rename_i notExhausted
    rcases found with _ | ⟨distance, length⟩
    · dsimp only
      rw [add16_eq_EncAdvanceWf scanLow (by decide) (by omega)]
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_TAG_BIT)
        (wfCore_scan_EncAdvanceWf core (scan := e.matchScanIndex + 1) (length := 0) (position := e.matchPos)
          (by omega) (by decide) (by omega)) (by decide) (fun _ => sound), rfl⟩
    · obtain ⟨_, _, lengthLow', lengthMax, _⟩ := matched
      have fits : length ≤ 16 ∧ e.matchScanIndex + length ≤ e.inputSize := by
        unfold searchMaxLength at lengthMax
        split at lengthMax
        · rw [norm16_eq_EncAdvanceWf (by omega) (by omega)] at lengthMax
          omega
        · omega
      dsimp only
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_TAG_BIT)
        (wfCore_scan_EncAdvanceWf core (length := length) (position := distance) scanLow ⟨by omega, fits.1⟩
          fits.2) (by decide) (fun _ => sound), rfl⟩

theorem yieldTagBit_wf_EncAdvanceWf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (state : e.state = Encoder.YIELD_TAG_BIT) (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    Passed_EncAdvanceWf e { (stYieldTagBit e count bufSize).2.1 with
        state := BV.norm 8 (stYieldTagBit e count bufSize).1 }
      count bufSize (stYieldTagBit e count bufSize).2.2 := by
  have searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH := by
    rw [state]; decide
  unfold stYieldTagBit
  split
  · rename_i room
    have below := below_of_ult_EncAdvanceWf countRange.2 room
    split
    · have pushed := pushBits_wf_EncAdvanceWf wf (count := 1) (bits := LITERAL_MARKER) (by decide) (by decide)
      generalize pushBits e 1 LITERAL_MARKER = step at pushed
      obtain ⟨e', bytes⟩ := step
      obtain ⟨stepWf, stepState, flags, _, length, bytes⟩ := pushed
      dsimp only at stepWf stepState flags length bytes ⊢
      have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_LITERAL) (encWfCore_EncAdvanceWf stepWf) (by decide)
        (fun _ => stepSound), by omega, bytes, flags⟩
    · have pushed := pushBits_wf_EncAdvanceWf wf (count := 1) (bits := BACKREF_MARKER) (by decide) (by decide)
      generalize pushBits e 1 BACKREF_MARKER = step at pushed
      obtain ⟨e', bytes⟩ := step
      obtain ⟨stepWf, stepState, flags, _, length, bytes⟩ := pushed
      dsimp only at stepWf stepState flags length bytes ⊢
      have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_INDEX)
        (wfCore_outgoing_EncAdvanceWf (encWfCore_EncAdvanceWf stepWf) (count := 8)
          (binaryTotal16_range_EncAdvanceWf .sub e'.matchPos 1)
          (by decide)) (by decide) (fun _ => stepSound), by omega, bytes, flags⟩
  · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_TAG_BIT) (encWfCore_EncAdvanceWf wf) (by decide)
      (fun _ => encWfSound_EncAdvanceWf wf searching), by simpa using countRange.2, noBytes_EncAdvanceWf, rfl⟩

theorem yieldLiteral_wf_EncAdvanceWf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (state : e.state = Encoder.YIELD_LITERAL) (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    Passed_EncAdvanceWf e { (stYieldLiteral e count bufSize).2.1 with
        state := BV.norm 8 (stYieldLiteral e count bufSize).1 }
      count bufSize (stYieldLiteral e count bufSize).2.2 := by
  have searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH := by
    rw [state]; decide
  unfold stYieldLiteral
  split
  · rename_i room
    have below := below_of_ult_EncAdvanceWf countRange.2 room
    have pushed := pushLiteralByte_wf_EncAdvanceWf wf
    generalize pushLiteralByte e = step at pushed
    obtain ⟨e', bytes⟩ := step
    obtain ⟨stepWf, stepState, flags, length, bytes⟩ := pushed
    dsimp only at stepWf stepState flags length bytes ⊢
    have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
    exact ⟨encWf_store_EncAdvanceWf (next := Encoder.SEARCH) (encWfCore_EncAdvanceWf stepWf) (by decide)
      (fun _ => stepSound), by omega, bytes, flags⟩
  · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_LITERAL) (encWfCore_EncAdvanceWf wf) (by decide)
      (fun _ => encWfSound_EncAdvanceWf wf searching), by simpa using countRange.2, noBytes_EncAdvanceWf, rfl⟩

theorem yieldBrIndex_wf_EncAdvanceWf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (state : e.state = Encoder.YIELD_BR_INDEX) (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    Passed_EncAdvanceWf e { (stYieldBrIndex e count bufSize).2.1 with
        state := BV.norm 8 (stYieldBrIndex e count bufSize).1 }
      count bufSize (stYieldBrIndex e count bufSize).2.2 := by
  have searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH := by
    rw [state]; decide
  unfold stYieldBrIndex
  split
  · rename_i room
    have below := below_of_ult_EncAdvanceWf countRange.2 room
    have pushed := pushOutgoingBits_wf_EncAdvanceWf wf
    generalize pushOutgoingBits e = result at pushed
    obtain ⟨sent, e', bytes⟩ := result
    obtain ⟨stepWf, stepState, flags, length, bytes⟩ := pushed
    dsimp only at stepWf stepState flags length bytes ⊢
    have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
    split
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_INDEX) (encWfCore_EncAdvanceWf stepWf) (by decide)
        (fun _ => stepSound), by simp only []; omega, bytes, flags⟩
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_LENGTH)
        (wfCore_outgoing_EncAdvanceWf (encWfCore_EncAdvanceWf stepWf) (count := 4)
          (binaryTotal16_range_EncAdvanceWf .sub e'.matchLength 1)
          (by decide)) (by decide) (fun _ => stepSound), by simp only []; omega, bytes, flags⟩
  · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_INDEX) (encWfCore_EncAdvanceWf wf) (by decide)
      (fun _ => encWfSound_EncAdvanceWf wf searching), by simpa using countRange.2, noBytes_EncAdvanceWf, rfl⟩

theorem yieldBrLength_wf_EncAdvanceWf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (state : e.state = Encoder.YIELD_BR_LENGTH) (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    Passed_EncAdvanceWf e { (stYieldBrLength e count bufSize).2.1 with
        state := BV.norm 8 (stYieldBrLength e count bufSize).1 }
      count bufSize (stYieldBrLength e count bufSize).2.2 := by
  have searching : Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH := by
    rw [state]; decide
  unfold stYieldBrLength
  split
  · rename_i room
    have below := below_of_ult_EncAdvanceWf countRange.2 room
    have pushed := pushOutgoingBits_wf_EncAdvanceWf wf
    generalize pushOutgoingBits e = result at pushed
    obtain ⟨sent, e', bytes⟩ := result
    obtain ⟨stepWf, stepState, flags, length, bytes⟩ := pushed
    dsimp only at stepWf stepState flags length bytes ⊢
    have stepSound := encWfSound_EncAdvanceWf stepWf (stepState ▸ searching)
    have core := encWfCore_EncAdvanceWf stepWf
    split
    · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_LENGTH) core (by decide)
        (fun _ => stepSound), by simp only []; omega, bytes, flags⟩
    · obtain ⟨_, _, _, _, sizeHigh, scanLow, lengthLow, _, scanEnd, _⟩ := id core
      rw [add16_eq_EncAdvanceWf scanLow lengthLow (by omega)]
      exact ⟨encWf_store_EncAdvanceWf (next := Encoder.SEARCH)
        (wfCore_scan_EncAdvanceWf core (scan := e'.matchScanIndex + e'.matchLength) (length := 0)
          (position := e'.matchPos) (by omega) (by decide) (by omega)) (by decide)
        (fun _ => stepSound), by simp only []; omega, bytes, flags⟩
  · exact ⟨encWf_store_EncAdvanceWf (next := Encoder.YIELD_BR_LENGTH) (encWfCore_EncAdvanceWf wf) (by decide)
      (fun _ => encWfSound_EncAdvanceWf wf searching), by simpa using countRange.2, noBytes_EncAdvanceWf, rfl⟩

theorem encAdvance_wf {e next : Enc} {bytes : List Int} {count bufSize : Int}
    (wf : EncWf e) (advance : EncAdvance count bufSize e next bytes)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    EncWf next ∧ count + bytes.length ≤ bufSize ∧ ByteString bytes ∧ next.flags = e.flags := by
  have empty : count + (([] : List Int).length : Int) ≤ bufSize := by simpa using countRange.2
  cases advance with
  | filled _ =>
      obtain ⟨core, sound⟩ := doIndexing_wf_EncAdvanceWf (encWfCore_EncAdvanceWf wf)
      refine ⟨encWf_of_core_EncAdvanceWf (x := { doIndexing e with state := Encoder.SEARCH }) core ?_
        (fun _ => sound), empty, noBytes_EncAdvanceWf, rfl⟩
      show 0 ≤ Encoder.SEARCH ∧ Encoder.SEARCH ≤ 9
      decide
  | search searching matched =>
      obtain ⟨stepWf, flags⟩ := search_wf_EncAdvanceWf wf searching matched
      exact ⟨stepWf, empty, noBytes_EncAdvanceWf, flags⟩
  | yieldTagBit state => exact yieldTagBit_wf_EncAdvanceWf wf state countRange
  | yieldLiteral state => exact yieldLiteral_wf_EncAdvanceWf wf state countRange
  | yieldBrIndex state => exact yieldBrIndex_wf_EncAdvanceWf wf state countRange
  | yieldBrLength state => exact yieldBrLength_wf_EncAdvanceWf wf state countRange
  | saveBacklog _ =>
      exact ⟨encWf_store_EncAdvanceWf (saveBacklog_wf_EncAdvanceWf (encWfCore_EncAdvanceWf wf)) (by decide)
        (fun outside => absurd outside (by decide)), empty, noBytes_EncAdvanceWf, rfl⟩

/-- `256 + input_size` on 16 bits. -/
theorem add16_256_EncInvFilled {n : Int} (low : 0 ≤ n) (high : n ≤ 256) :
    BV.binaryTotal 16 .add 256 n = 256 + n := by
  simp only [bvx_add, Int.reducePow]; omega

/-- A block written at 0 is read back below its length. -/
theorem writeBlock_zero_getD_EncInvFilled (contents cells : List Int) {position : Nat}
    (inside : position < cells.length) :
    (writeBlock contents 0 cells).getD position 0 = cells.getD position 0 := by
  simp [writeBlock, List.getD_eq_getElem?_getD, List.getElem?_append_left inside]

theorem writeBlock_zero_length_EncInvFilled (contents cells : List Int)
    (fits : cells.length ≤ contents.length) :
    (writeBlock contents 0 cells).length = contents.length := by
  simp [writeBlock]
  omega

/-- What `do_indexing` stores ends the chain or points to an earlier copy of the byte. -/
theorem prevOccurrence_sound_EncInvFilled {buffer : List Int} (bytes : ByteString buffer)
    (position : Nat) :
    prevOccurrence buffer position = 0xFFFF ∨
      (0 ≤ prevOccurrence buffer position ∧ prevOccurrence buffer position < position ∧
        buffer.getD (prevOccurrence buffer position).toNat 0 = buffer.getD position 0) := by
  have norm8 : ∀ j : Nat, BV.norm 8 (buffer.getD j 0) = buffer.getD j 0 := by
    intro j
    have range : 0 ≤ buffer.getD j 0 ∧ buffer.getD j 0 < 256 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : buffer[j]? with
      | none => simp
      | some value => exact bytes value (List.mem_of_getElem? h)
    generalize buffer.getD j 0 = value at range ⊢
    simp only [bvx_norm, Int.reducePow]
    omega
  unfold prevOccurrence
  simp only
  cases found : (List.range position).reverse.find?
      (fun j => BV.norm 8 (buffer.getD j 0) = BV.norm 8 (buffer.getD position 0)) with
  | none => exact Or.inl rfl
  | some j =>
    right
    simp only [Int.ofNat_eq_natCast]
    have mem := List.mem_of_find?_eq_some found
    have same := List.find?_some found
    simp only [List.mem_reverse, List.mem_range] at mem
    simp only [decide_eq_true_eq, norm8] at same
    refine ⟨by omega, by omega, ?_⟩
    simpa using same

theorem encInv_filled {input out : List Int} {base : Nat} {e : Enc}
    (inv : EncInv input out base e) (state : e.state = Encoder.FILLED) :
    EncInv input out base { doIndexing e with state := Encoder.SEARCH } := by
  obtain ⟨wf, inputBytes, outBytes, holds, flags, symbols, encSymbols, phase⟩ := inv
  obtain ⟨indexLength, bufferLength, bufferBytes, size0, size1, scan0, length0, length1,
    scanLength, bits0, bits1, count0, count1, flagValues, state0, state1, byte0, byte1,
    bitIndex, aligned, -⟩ := wf
  have indexEnd : BV.binaryTotal 16 .add 256 e.inputSize = 256 + e.inputSize :=
    add16_256_EncInvFilled size0 size1
  have cellsLength :
      ((List.range (BV.binaryTotal 16 .add 256 e.inputSize).toNat).map
        (prevOccurrence e.buffer)).length = (256 + e.inputSize).toNat := by
    simp [indexEnd]
  refine ⟨⟨?_, bufferLength, bufferBytes, size0, size1, scan0, length0, length1, scanLength,
    bits0, bits1, count0, count1, flagValues, by simp [Encoder.SEARCH], by simp [Encoder.SEARCH], byte0, byte1, bitIndex,
    aligned, fun _ position bound => ?_⟩, inputBytes, outBytes, holds, ?_, symbols, encSymbols,
    ?_⟩
  · simp only [doIndexing]
    rw [writeBlock_zero_length_EncInvFilled _ _ (by rw [cellsLength, indexLength]; omega), indexLength]
  · simp only [doIndexing] at bound ⊢
    have inside : position < ((List.range (BV.binaryTotal 16 .add 256 e.inputSize).toNat).map
        (prevOccurrence e.buffer)).length := by
      rw [cellsLength]; omega
    rw [writeBlock_zero_getD_EncInvFilled _ _ inside]
    have read : ((List.range (BV.binaryTotal 16 .add 256 e.inputSize).toNat).map
        (prevOccurrence e.buffer)).getD position 0 = prevOccurrence e.buffer position := by
      simp only [List.length_map, List.length_range] at inside
      simp [List.getD_eq_getElem?_getD, inside]
    rw [read]
    exact prevOccurrence_sound_EncInvFilled bufferBytes position
  · obtain ⟨notFull, finishing⟩ := flags
    refine ⟨fun _ => ⟨by simp [Encoder.SEARCH, Encoder.NOT_FULL],
      by simp [Encoder.SEARCH, Encoder.SAVE_BACKLOG]⟩, fun done => ?_⟩
    simp only [Encoder.SEARCH, Encoder.FLUSH_BITS, Encoder.DONE] at done
    omega
  · rcases phase with ⟨-, rest⟩ | ⟨wrong, -⟩ | ⟨wrong, -⟩ | ⟨wrong, -⟩ | ⟨wrong, -⟩ | ⟨wrong, -⟩ |
        ⟨wrong, -⟩
    · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), rest⟩
    all_goals (rw [state] at wrong; simp [Encoder.FILLED, Encoder.YIELD_TAG_BIT,
      Encoder.YIELD_LITERAL, Encoder.YIELD_BR_INDEX, Encoder.YIELD_BR_LENGTH, Encoder.DONE] at wrong)

theorem norm_of_range_EncInvSearch {width : Nat} {value : Int}
    (low : 0 ≤ value) (high : value < 2 ^ width) : BV.norm width value = value := by
  rw [bvx_norm]; exact Int.emod_eq_of_lt low high

theorem add16_eq_EncInvSearch {left right : Int} (leftLow : 0 ≤ left) (rightLow : 0 ≤ right)
    (high : left + right < 65536) : BV.binaryTotal 16 .add left right = left + right := by
  simp only [bvx_add, Int.reducePow]; omega

theorem getD_byte_EncInvSearch {values : List Int} (bytes : ByteString values) (position : Nat) :
    0 ≤ values.getD position 0 ∧ values.getD position 0 < 256 := by
  by_cases inside : position < values.length
  · rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos inside]
    exact bytes _ (List.getElem_mem inside)
  · rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_neg inside]
    decide

theorem finishing_eq_EncInvSearch {flags : Int} (zeroOrOne : flags = 0 ∨ flags = 1) :
    BV.binaryTotal 8 .and flags Encoder.FLAG_IS_FINISHING = flags := by
  rcases zeroOrOne with h | h <;> subst h <;> decide

theorem encInv_search {input out : List Int} {base : Nat} {e : Enc} {found : Option (Int × Int)}
    (inv : EncInv input out base e) (state : e.state = Encoder.SEARCH) (matched : MatchFound e found) :
    EncInv input out base
      { (stStepSearch e found).2 with state := BV.norm 8 (stStepSearch e found).1 } := by
  obtain ⟨wf, inputBytes, outBytes, holds, flagsInv, symbols, encSymbols, phase⟩ := inv
  have searching : e.matchLength = 0 ∧ streamBits out ++ (encPendingBits e) = symbolsBits symbols ∧
      expand symbols = input.take (base + e.matchScanIndex.toNat) := by
    unfold EncPhase at phase
    simp only [state, Encoder.SEARCH, Encoder.NOT_FULL, Encoder.FILLED, Encoder.SAVE_BACKLOG,
      Encoder.FLUSH_BITS, Encoder.YIELD_TAG_BIT, Encoder.YIELD_LITERAL, Encoder.YIELD_BR_INDEX,
      Encoder.YIELD_BR_LENGTH, Encoder.DONE] at phase
    simpa using phase
  obtain ⟨noMatch, written, expanded⟩ := searching
  obtain ⟨indexLength, bufferLength, bufferBytes, sizeLow, sizeHigh, scanLow, lengthLow,
    lengthHigh, scanFits, bitsLow, bitsHigh, countLow, countHigh, flagsRange, stateLow,
    stateHigh, byteLow, byteHigh, bitIndex, byteAligned, sound⟩ := wf
  have indexSound : IndexSound e := sound (by rw [state]; decide)
  unfold stStepSearch
  rw [finishing_eq_EncInvSearch flagsRange]
  by_cases exhausted : e.inputSize - (if e.flags ≠ 0 then 1 else 16) < e.matchScanIndex
  · rw [if_pos exhausted]
    rcases flagsRange with finishing | finishing
    · rw [if_neg (by simp [finishing]),
        show BV.norm 8 Encoder.SAVE_BACKLOG = Encoder.SAVE_BACKLOG by decide]
      refine ⟨⟨indexLength, bufferLength, bufferBytes, sizeLow, sizeHigh, scanLow, lengthLow,
        lengthHigh, scanFits, bitsLow, bitsHigh, countLow, countHigh, Or.inl finishing,
        by dsimp only; decide, by dsimp only; decide, byteLow, byteHigh, bitIndex, byteAligned,
        fun _ => indexSound⟩,
        inputBytes, outBytes, holds, ⟨fun absurd => by simp [finishing] at absurd, fun saving => ?_⟩,
        symbols, encSymbols, Or.inl ⟨by dsimp only; decide, noMatch, written, expanded⟩⟩
      dsimp only at saving
      simp [Encoder.SAVE_BACKLOG, Encoder.FLUSH_BITS, Encoder.DONE] at saving
    · simp only [finishing] at exhausted
      rw [if_pos (by simp [finishing]),
        show BV.norm 8 Encoder.FLUSH_BITS = Encoder.FLUSH_BITS by decide]
      refine ⟨⟨indexLength, bufferLength, bufferBytes, sizeLow, sizeHigh, scanLow, lengthLow,
        lengthHigh, scanFits, bitsLow, bitsHigh, countLow, countHigh, Or.inr finishing,
        by dsimp only; decide, by dsimp only; decide, byteLow, byteHigh, bitIndex, byteAligned,
        fun _ => indexSound⟩,
        inputBytes, outBytes, holds, ⟨fun _ => by dsimp only; decide, fun _ => ⟨finishing, ?_⟩⟩,
        symbols, encSymbols, Or.inl ⟨by dsimp only; decide, noMatch, written, expanded⟩⟩
      dsimp only
      omega
  · rw [if_neg exhausted]
    have room : e.matchScanIndex + 1 ≤ e.inputSize := by split at exhausted <;> omega
    have tagState : BV.norm 8 Encoder.YIELD_TAG_BIT = Encoder.YIELD_TAG_BIT := by decide
    cases found with
    | none =>
      dsimp only
      rw [tagState, add16_eq_EncInvSearch scanLow (by decide) (by omega)]
      refine ⟨⟨indexLength, bufferLength, bufferBytes, sizeLow, sizeHigh, by dsimp only; omega,
        by dsimp only; decide, by dsimp only; decide, by dsimp only; omega, bitsLow, bitsHigh,
        countLow, countHigh, flagsRange, by dsimp only; decide, by dsimp only; decide, byteLow,
        byteHigh, bitIndex, byteAligned, fun _ => indexSound⟩,
        inputBytes, outBytes, holds,
        ⟨fun _ => ⟨by dsimp only; decide, by dsimp only; decide⟩,
          fun flushing => absurd flushing (by dsimp only; decide)⟩,
        symbols, encSymbols, Or.inr (Or.inl ⟨rfl, rfl, by dsimp only; omega,
          written, ?_⟩)⟩
      dsimp only
      rw [expanded]
      congr 1
      omega
    | some reported =>
      obtain ⟨distance, length⟩ := reported
      obtain ⟨distanceLow, distanceHigh, lengthAtLeast, lengthMax, repeats⟩ := matched
      have lengthFits : length ≤ e.inputSize - e.matchScanIndex ∧ length ≤ 16 := by
        unfold searchMaxLength at lengthMax
        split at lengthMax
        · rw [norm_of_range_EncInvSearch (by omega) (by omega)] at lengthMax
          omega
        · omega
      have searchEnd_eq : searchEnd e = 256 + e.matchScanIndex :=
        add16_eq_EncInvSearch (by decide) scanLow (by omega)
      dsimp only
      rw [tagState]
      refine ⟨⟨indexLength, bufferLength, bufferBytes, sizeLow, sizeHigh, scanLow,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, bitsLow, bitsHigh,
        countLow, countHigh, flagsRange, by dsimp only; decide, by dsimp only; decide, byteLow,
        byteHigh, bitIndex, byteAligned, fun _ => indexSound⟩,
        inputBytes, outBytes, holds,
        ⟨fun _ => ⟨by dsimp only; decide, by dsimp only; decide⟩,
          fun flushing => absurd flushing (by dsimp only; decide)⟩,
        symbols, encSymbols, Or.inr (Or.inr (Or.inl ⟨rfl,
          by dsimp only; omega, ?_, written, expanded⟩))⟩
      dsimp only
      refine ⟨by omega, by omega, by omega, by omega, by have := holds.1; omega, ?_⟩
      intro i below
      have source := holds.2 (256 + e.matchScanIndex.toNat + i - distance.toNat) (by omega)
      have target := holds.2 (256 + e.matchScanIndex.toNat + i) (by omega)
      have same := repeats i (by omega)
      rw [searchEnd_eq,
        show (256 + e.matchScanIndex - distance + i).toNat =
          256 + e.matchScanIndex.toNat + i - distance.toNat by omega,
        show (256 + e.matchScanIndex + i).toNat = 256 + e.matchScanIndex.toNat + i by omega,
        norm_of_range_EncInvSearch (getD_byte_EncInvSearch bufferBytes _).1 (getD_byte_EncInvSearch bufferBytes _).2,
        norm_of_range_EncInvSearch (getD_byte_EncInvSearch bufferBytes _).1 (getD_byte_EncInvSearch bufferBytes _).2,
        source, target] at same
      rw [show 256 + (base + e.matchScanIndex.toNat) + i =
          base + (256 + e.matchScanIndex.toNat + i) by omega,
        show base + (256 + e.matchScanIndex.toNat + i) - distance.toNat =
          base + (256 + e.matchScanIndex.toNat + i - distance.toNat) by omega]
      exact same.symm

theorem streamBits_append_EncInvYieldTagBit (left right : List Int) :
    streamBits (left ++ right) = streamBits left ++ streamBits right := by
  simp [streamBits]

/-- A pass of `push_bits` with one bit, read back field by field: the encoder
is the old one with a new `current_byte` and `bit_index`, the bits written grow
by the tag. -/
theorem pushTag_EncInvYieldTagBit {e : Enc} {bit : Int} (wf : EncWf e) (bitRange : 0 ≤ bit ∧ bit < 256) :
    ∃ currentByte bitIndex,
      (pushBits e 1 bit).1 = { e with currentByte := currentByte, bitIndex := bitIndex } ∧
      streamBits (pushBits e 1 bit).2 ++ (encPendingBits (pushBits e 1 bit).1) =
        (encPendingBits e) ++ natBits 1 bit.toNat ∧
      ByteString (pushBits e 1 bit).2 ∧ EncWf (pushBits e 1 bit).1 := by
  obtain ⟨spec, -, bytes, frame, wf'⟩ := pushBits_spec (count := 1) (bits := bit) wf
    (by omega) bitRange
  exact ⟨_, _, frame, by simpa using spec, bytes, wf'⟩

/-- A 16-bit subtraction that does not wrap. -/
theorem sub16_eq_EncInvYieldTagBit {left right : Int} (rightRange : 0 ≤ right ∧ right ≤ left)
    (below : left < 65536) : BV.binaryTotal 16 .sub left right = left - right := by
  obtain ⟨_, _⟩ := rightRange
  simp only [bvx_sub, Int.reducePow]; omega

/-- The output grown by bytes of a byte string is a byte string. -/
theorem byteString_append_EncInvYieldTagBit {out pushed : List Int} (outBytes : ByteString out)
    (pushedBytes : ByteString pushed) : ByteString (out ++ pushed) := by
  intro value mem
  rcases List.mem_append.mp mem with mem | mem
  · exact outBytes value mem
  · exact pushedBytes value mem

/-- `EncWf` of the encoder after `push_bits`, with a new state among the yield
states and possibly new outgoing bits. -/
theorem encWf_after_EncInvYieldTagBit {e e' : Enc} {state outgoingBits outgoingBitsCount : Int}
    (wf : EncWf e) (wf' : EncWf e') (same : e'.index = e.index ∧ e'.buffer = e.buffer ∧
      e'.inputSize = e.inputSize ∧ e'.matchScanIndex = e.matchScanIndex ∧
      e'.matchLength = e.matchLength)
    (wasYield : e.state = Encoder.YIELD_TAG_BIT)
    (stateRange : Encoder.SEARCH ≤ state ∧ state ≤ Encoder.YIELD_BR_LENGTH)
    (bitsRange : 0 ≤ outgoingBits ∧ outgoingBits < 65536)
    (countRange : 0 ≤ outgoingBitsCount ∧ outgoingBitsCount ≤ 8) :
    EncWf { e' with
      state := state, outgoingBits := outgoingBits, outgoingBitsCount := outgoingBitsCount } := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, sound⟩ := wf'
  have soundOld := wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have indexSound : IndexSound e' := by
    have := soundOld (by simp [wasYield, Encoder.SEARCH, Encoder.YIELD_TAG_BIT,
      Encoder.YIELD_BR_LENGTH])
    unfold IndexSound at this ⊢
    rw [same.1, same.2.1, same.2.2.1]
    exact this
  simp only [Encoder.SEARCH, Encoder.YIELD_BR_LENGTH] at stateRange
  exact ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, bitsRange.1, bitsRange.2, countRange.1,
    countRange.2, i14, show 0 ≤ state by omega, show state ≤ 9 by omega, i17, i18, i19, i20, fun _ => indexSound⟩

theorem encInv_yieldTagBit {input out : List Int} {base : Nat} {e : Enc} {count bufSize : Int}
    (inv : EncInv input out base e) (state : e.state = Encoder.YIELD_TAG_BIT)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    let step := stYieldTagBit e count bufSize
    EncInv input (out ++ step.2.2) base { step.2.1 with state := BV.norm 8 step.1 } := by
  obtain ⟨wf, inputBytes, outBytes, holds, flags, symbols, symbolsOk, phase⟩ := inv
  intro step
  unfold step stYieldTagBit
  split
  · split
    · rename_i literal
      obtain ⟨currentByte, bitIndex, frame, bits, pushedBytes, wf'⟩ :=
        pushTag_EncInvYieldTagBit (bit := LITERAL_MARKER) wf (by decide)
      generalize pushBits e 1 LITERAL_MARKER = pushed at frame bits pushedBytes wf' ⊢
      obtain ⟨e', bytes⟩ := pushed
      simp only at frame bits pushedBytes wf' ⊢
      subst frame
      have norm : BV.norm 8 Encoder.YIELD_LITERAL = Encoder.YIELD_LITERAL := by decide
      simp only [norm]
      have wfOld := wf
      obtain ⟨-, -, -, -, -, -, -, -, -, bitsLow, bitsHigh, countLow, countHigh, -⟩ := wfOld
      refine ⟨encWf_after_EncInvYieldTagBit (outgoingBits := e.outgoingBits)
          (outgoingBitsCount := e.outgoingBitsCount) wf wf' ⟨rfl, rfl, rfl, rfl, rfl⟩ state
          (by decide) ⟨bitsLow, bitsHigh⟩ ⟨countLow, countHigh⟩,
        inputBytes, byteString_append_EncInvYieldTagBit outBytes pushedBytes, holds, ?_, symbols, symbolsOk, ?_⟩
      · refine ⟨fun _ => ?_, fun done => ?_⟩
        · simp [Encoder.YIELD_LITERAL, Encoder.NOT_FULL, Encoder.SAVE_BACKLOG]
        · simp [Encoder.YIELD_LITERAL, Encoder.FLUSH_BITS, Encoder.DONE] at done
      · unfold EncPhase at phase
        rcases phase with ⟨others, -⟩ | ⟨-, -, scanned, written, expanded⟩ | ⟨-, pending, -⟩ |
            ⟨other, -⟩ | ⟨other, -⟩ | ⟨other, -⟩ | ⟨other, -⟩
        · simp [state, Encoder.YIELD_TAG_BIT, Encoder.NOT_FULL, Encoder.FILLED, Encoder.SEARCH,
            Encoder.SAVE_BACKLOG, Encoder.FLUSH_BITS] at others
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, literal, scanned, ?_, expanded⟩)))
          rw [streamBits_append_EncInvYieldTagBit, List.append_assoc, ← written, List.append_assoc]
          exact congrArg (streamBits out ++ ·) bits
        · omega
        all_goals simp [state, Encoder.YIELD_TAG_BIT, Encoder.YIELD_LITERAL, Encoder.YIELD_BR_INDEX,
          Encoder.YIELD_BR_LENGTH, Encoder.DONE] at other
    · rename_i backref
      obtain ⟨currentByte, bitIndex, frame, bits, pushedBytes, wf'⟩ :=
        pushTag_EncInvYieldTagBit (bit := BACKREF_MARKER) wf (by decide)
      generalize pushBits e 1 BACKREF_MARKER = pushed at frame bits pushedBytes wf' ⊢
      obtain ⟨e', bytes⟩ := pushed
      simp only at frame bits pushedBytes wf' ⊢
      subst frame
      have norm : BV.norm 8 Encoder.YIELD_BR_INDEX = Encoder.YIELD_BR_INDEX := by decide
      simp only [norm]
      unfold EncPhase at phase
      rcases phase with ⟨others, -⟩ | ⟨-, literal, -⟩ | ⟨-, pending, matched, written, expanded⟩ |
          ⟨other, -⟩ | ⟨other, -⟩ | ⟨other, -⟩ | ⟨other, -⟩
      · simp [state, Encoder.YIELD_TAG_BIT, Encoder.NOT_FULL, Encoder.FILLED, Encoder.SEARCH,
          Encoder.SAVE_BACKLOG, Encoder.FLUSH_BITS] at others
      · exact absurd literal backref
      · have distance : 1 ≤ e.matchPos ∧ e.matchPos ≤ 256 := by
          have := matched.1
          have := matched.2.1
          omega
        have outgoing : BV.binaryTotal 16 .sub e.matchPos 1 = e.matchPos - 1 :=
          sub16_eq_EncInvYieldTagBit (by omega) (by omega)
        rw [outgoing]
        refine ⟨encWf_after_EncInvYieldTagBit wf wf' ⟨rfl, rfl, rfl, rfl, rfl⟩ state (by decide)
            ⟨by omega, by omega⟩ ⟨by decide, by decide⟩,
          inputBytes, byteString_append_EncInvYieldTagBit outBytes pushedBytes, holds, ?_, symbols, symbolsOk, ?_⟩
        · refine ⟨fun _ => ?_, fun done => ?_⟩
          · simp [Encoder.YIELD_BR_INDEX, Encoder.NOT_FULL, Encoder.SAVE_BACKLOG]
          · simp [Encoder.YIELD_BR_INDEX, Encoder.FLUSH_BITS, Encoder.DONE] at done
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, pending, matched, expanded, Or.inl ⟨rfl, rfl, ?_⟩⟩))))
          rw [streamBits_append_EncInvYieldTagBit, List.append_assoc, ← written, List.append_assoc]
          exact congrArg (streamBits out ++ ·) bits
      all_goals simp [state, Encoder.YIELD_TAG_BIT, Encoder.YIELD_LITERAL, Encoder.YIELD_BR_INDEX,
        Encoder.YIELD_BR_LENGTH, Encoder.DONE] at other
  · have norm : BV.norm 8 Encoder.YIELD_TAG_BIT = e.state := by rw [state]; decide
    rw [List.append_nil, norm]
    exact ⟨wf, inputBytes, outBytes, holds, flags, symbols, symbolsOk, phase⟩

/-- `BV.norm` leaves a value of its width alone. -/
theorem norm_of_range_EncInvYieldLiteral {width : Nat} {value : Int}
    (low : 0 ≤ value) (high : value < 2 ^ width) : BV.norm width value = value := by
  rw [bvx_norm]; exact Int.emod_eq_of_lt low high

/-- `match_scan_index - 1` on 16 bits. -/
theorem sub16_one_EncInvYieldLiteral {value : Int} (low : 1 ≤ value) (high : value < 65536) :
    BV.binaryTotal 16 .sub value 1 = value - 1 := by
  simp only [bvx_sub, Int.reducePow]; omega

/-- `256 + processed` on 16 bits. -/
theorem add16_256_EncInvYieldLiteral {value : Int} (low : 0 ≤ value) (high : value < 65280) :
    BV.binaryTotal 16 .add 256 value = 256 + value := by
  simp only [bvx_add, Int.reducePow]; omega

theorem getD_byte_EncInvYieldLiteral {values : List Int} (bytes : ByteString values) (position : Nat) :
    0 ≤ values.getD position 0 ∧ values.getD position 0 < 256 := by
  by_cases inside : position < values.length
  · rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos inside]
    exact bytes _ (List.getElem_mem inside)
  · rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_neg inside]
    decide

/-- A literal appends its byte to the output. -/
theorem expand_literal_EncInvYieldLiteral (symbols : List Symbol) (byte : Nat) :
    expand (symbols ++ [.literal byte]) = expand symbols ++ [Int.ofNat byte] := by
  have appended : applyAll initialWindow (symbols ++ [.literal byte]) =
      applyAll initialWindow symbols ++ [Int.ofNat byte] := by
    simp [applyAll, List.foldl_append, Symbol.apply]
  have hlen : initialWindow.length = 256 := List.length_replicate
  unfold expand
  rw [appended, applyAll_initial, ← hlen]
  simp

theorem encInv_yieldLiteral {input out : List Int} {base : Nat} {e : Enc} {count bufSize : Int}
    (inv : EncInv input out base e) (state : e.state = Encoder.YIELD_LITERAL)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    let step := stYieldLiteral e count bufSize
    EncInv input (out ++ step.2.2) base { step.2.1 with state := BV.norm 8 step.1 } := by
  obtain ⟨wf, inputBytes, outBytes, holds, flagsInv, symbols, encSymbols, phase⟩ := inv
  intro step
  by_cases room : BV.relation 64 .ult count bufSize = true
  case neg =>
    have same : step = (Encoder.YIELD_LITERAL, e, []) := by simp [step, stYieldLiteral, room]
    have stays : BV.norm 8 Encoder.YIELD_LITERAL = e.state := by rw [state]; rfl
    rw [same]
    simp only [List.append_nil, stays]
    exact (⟨wf, inputBytes, outBytes, holds, flagsInv, symbols, encSymbols, phase⟩ :
      EncInv input out base e)
  have literal : e.matchLength = 0 ∧ 1 ≤ e.matchScanIndex ∧
      streamBits out ++ (encPendingBits e) = symbolsBits symbols ++ [true] ∧
      expand symbols = input.take (base + e.matchScanIndex.toNat - 1) := by
    unfold EncPhase at phase
    simp only [state, Encoder.SEARCH, Encoder.NOT_FULL, Encoder.FILLED, Encoder.SAVE_BACKLOG,
      Encoder.FLUSH_BITS, Encoder.YIELD_TAG_BIT, Encoder.YIELD_LITERAL, Encoder.YIELD_BR_INDEX,
      Encoder.YIELD_BR_LENGTH, Encoder.DONE] at phase
    simpa using phase
  obtain ⟨noMatch, scanLow, written, expanded⟩ := literal
  have ⟨indexLength, bufferLength, bufferBytes, sizeLow, sizeHigh, scanNonneg, lengthLow,
    lengthHigh, scanEnd, _, _, _, _, _, _, _, _, _, _, _, indexSound⟩ := wf
  obtain ⟨sizeEq, bufferEq⟩ := holds
  -- The literal is the byte at `match_scan_index - 1` of the input area.
  obtain ⟨scan, scanEq⟩ : ∃ scan : Nat, e.matchScanIndex = scan + 1 :=
    ⟨(e.matchScanIndex - 1).toNat, by omega⟩
  have offsetEq : BV.binaryTotal 16 .add 256 (BV.binaryTotal 16 .sub e.matchScanIndex 1) =
      ((255 + scan + 1 : Nat) : Int) := by
    rw [sub16_one_EncInvYieldLiteral scanLow (by omega), add16_256_EncInvYieldLiteral (by omega) (by omega)]
    omega
  have slot := bufferEq (255 + scan + 1) (by omega)
  have inputSlot : (virtualInput input).getD (base + (255 + scan + 1)) 0 =
      input.getD (base + scan) 0 := by
    have hlen : initialWindow.length = 256 := List.length_replicate
    rw [virtualInput, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
      show base + (255 + scan + 1) - 256 = base + scan by omega, ← List.getD_eq_getElem?_getD]
  obtain ⟨byte, byteDef⟩ : ∃ byte, byte = BV.norm 8 (e.buffer.getD (255 + scan + 1) 0) :=
    ⟨_, rfl⟩
  have byteEq : byte = input.getD (base + scan) 0 := by
    have range := getD_byte_EncInvYieldLiteral bufferBytes (255 + scan + 1)
    rw [byteDef, norm_of_range_EncInvYieldLiteral range.1 (by simpa using range.2), slot, inputSlot]
  have byteRange : 0 ≤ byte ∧ byte < 256 := by
    rw [byteEq]
    exact getD_byte_EncInvYieldLiteral inputBytes _
  have same : step = (Encoder.SEARCH, (pushBits e 8 byte).1, (pushBits e 8 byte).2) := by
    simp only [step, stYieldLiteral, room, if_true, pushLiteralByte, offsetEq, Int.toNat_natCast,
      byteDef]
  rw [same]
  obtain ⟨bits, pushedLength, pushedBytes, frame, wf'⟩ :=
    pushBits_spec wf (by omega : (0 : Int) ≤ 8 ∧ (8 : Int) ≤ 8) byteRange
  generalize pushBits e 8 byte = result at bits pushedLength pushedBytes frame wf'
  obtain ⟨e1, pushed⟩ := result
  obtain ⟨current, bitIndex, rfl⟩ :
      ∃ current bitIndex, e1 = { e with currentByte := current, bitIndex := bitIndex } :=
    ⟨_, _, frame⟩
  rw [show BV.norm 8 Encoder.SEARCH = Encoder.SEARCH from rfl]
  dsimp only
  refine ⟨?_, inputBytes, ?_, ⟨sizeEq, bufferEq⟩, ?_, symbols ++ [.literal byte.toNat], ?_, ?_⟩
  · obtain ⟨indexLength', bufferLength', bufferBytes', sizeLow', sizeHigh', scanNonneg', lengthLow',
      lengthHigh', scanEnd', outLow, outHigh, countLow, countHigh, flagsRange, -, -, currentLow,
      currentHigh, bitIndexOk, aligned, -⟩ := wf'
    exact ⟨indexLength', bufferLength', bufferBytes', sizeLow', sizeHigh', scanNonneg', lengthLow',
      lengthHigh', scanEnd', outLow, outHigh, countLow, countHigh, flagsRange,
      show (0 : Int) ≤ Encoder.SEARCH by decide, show Encoder.SEARCH ≤ (9 : Int) by decide,
      currentLow, currentHigh, bitIndexOk, aligned,
      fun _ => indexSound (by rw [state]; decide)⟩
  · intro value mem
    rcases List.mem_append.mp mem with old | new
    · exact outBytes value old
    · exact pushedBytes value new
  · refine ⟨fun _ => ⟨show Encoder.SEARCH ≠ Encoder.NOT_FULL by decide,
      show Encoder.SEARCH ≠ Encoder.SAVE_BACKLOG by decide⟩, fun done => ?_⟩
    rcases done with done | done
    · exact absurd done (show Encoder.SEARCH ≠ Encoder.FLUSH_BITS by decide)
    · exact absurd done (show Encoder.SEARCH ≠ Encoder.DONE by decide)
  · intro symbol mem
    rcases List.mem_append.mp mem with old | new
    · exact encSymbols symbol old
    · rw [List.mem_singleton.mp new]
      exact ⟨show byte.toNat < 256 by omega, fun _ _ absurd => nomatch absurd⟩
  · left
    refine ⟨Or.inr (Or.inr (Or.inl rfl)), noMatch, ?_, ?_⟩
    · change streamBits (out ++ pushed) ++ encPendingBits
          { e with currentByte := current, bitIndex := bitIndex } = _
      rw [streamBits, List.flatMap_append, ← streamBits, ← streamBits, List.append_assoc, bits,
        ← List.append_assoc, written]
      simp [symbolsBits, Symbol.bits]
    · change expand (symbols ++ [.literal byte.toNat]) =
          input.take (base + e.matchScanIndex.toNat)
      rw [expand_literal_EncInvYieldLiteral, expanded, Int.ofNat_eq_natCast, Int.toNat_of_nonneg byteRange.1, byteEq,
        scanEq, show (↑scan + 1 : Int).toNat = scan + 1 by omega,
        show base + (scan + 1) - 1 = base + scan by omega]
      have inside : base + scan < input.length := by omega
      rw [← Nat.add_assoc, List.take_add_one, List.getElem?_eq_getElem inside,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside]
      rfl

theorem norm_eq_of_range_EncInvYieldBrIndex {width : Nat} {value : Int} (nonnegative : 0 ≤ value)
    (below : value < (2 ^ width : Nat)) : BV.norm width value = value := by
  rw [bvx_norm]; exact Int.emod_eq_of_lt nonnegative (by exact_mod_cast below)

theorem sub16_eq_EncInvYieldBrIndex {left right : Int} (rightLow : 0 ≤ right) (le : right ≤ left)
    (fits : left < 65536) : BV.binaryTotal 16 .sub left right = left - right := by
  simp only [bvx_sub, Int.reducePow]; omega

theorem streamBits_append_EncInvYieldBrIndex (left right : List Int) :
    streamBits (left ++ right) = streamBits left ++ streamBits right := by
  simp only [streamBits, List.flatMap_append]

/-- `EncFlags` holds of any state in the middle of a symbol, whatever the
flags. -/
theorem yieldFlags_EncInvYieldBrIndex {e : Enc} (state : Int) (stateEq : e.state = state)
    (inner : Encoder.SEARCH < state ∧ state < Encoder.SAVE_BACKLOG) : EncFlags e := by
  unfold Encoder.SEARCH Encoder.SAVE_BACKLOG at inner
  refine ⟨fun _ => ⟨?_, ?_⟩, fun done => absurd done ?_⟩ <;>
    simp only [stateEq, Encoder.NOT_FULL, Encoder.SAVE_BACKLOG, Encoder.FLUSH_BITS,
      Encoder.DONE] <;> omega

theorem encInv_yieldBrIndex {input out : List Int} {base : Nat} {e : Enc} {count bufSize : Int}
    (inv : EncInv input out base e) (state : e.state = Encoder.YIELD_BR_INDEX)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    let step := stYieldBrIndex e count bufSize
    EncInv input (out ++ step.2.2) base { step.2.1 with state := BV.norm 8 step.1 } := by
  intro step
  obtain ⟨wf, inputBytes, outBytes, holds, flagsOk, symbols, symbolsOk, phase⟩ := inv
  rcases phase with ⟨states, _⟩ | ⟨wrong, _⟩ | ⟨wrong, _⟩ | ⟨wrong, _⟩ |
      ⟨_, lengthPos, matchAt, expanded, pending⟩ | ⟨wrong, _⟩ | ⟨wrong, _⟩
  · rw [state] at states
    rcases states with wrong | wrong | wrong | wrong | wrong <;> exact absurd wrong (by decide)
  all_goals try (rw [state] at wrong; exact absurd wrong (by decide))
  cases ready : BV.relation 64 .ult count bufSize with
  | false =>
    have idle : step = (Encoder.YIELD_BR_INDEX, e, []) := by
      simp only [step, stYieldBrIndex, ready, Bool.false_eq_true, if_false]
    rw [idle, show BV.norm 8 Encoder.YIELD_BR_INDEX = e.state by rw [state]; decide,
      List.append_nil]
    exact ⟨wf, inputBytes, outBytes, holds, flagsOk, symbols, symbolsOk,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨state, lengthPos, matchAt, expanded, pending⟩))))⟩
  | true =>
    have distance : 1 ≤ e.matchPos ∧ e.matchPos ≤ 256 := by
      have := matchAt.1; have := matchAt.2.1; omega
    rcases pending with ⟨count8, bitsEq, written⟩ | ⟨count0, written⟩
    · have bitsNorm : BV.norm 8 e.outgoingBits = e.matchPos - 1 := by
        rw [bitsEq]; exact norm_eq_of_range_EncInvYieldBrIndex (by omega) (by simp; omega)
      obtain ⟨spec, _, pushedBytes, frame, wf'⟩ :=
        pushBits_spec (count := 8) (bits := e.matchPos - 1) wf (by decide) ⟨by omega, by omega⟩
      generalize pushedEq : pushBits e 8 (e.matchPos - 1) = result at spec pushedBytes frame wf'
      obtain ⟨next, pushed⟩ := result
      obtain ⟨current, bitIndex, rfl⟩ :
          ∃ current bitIndex, next = { e with currentByte := current, bitIndex := bitIndex } :=
        ⟨_, _, frame⟩
      have sent : step = (Encoder.YIELD_BR_INDEX,
          { e with currentByte := current, bitIndex := bitIndex, outgoingBitsCount := 0 },
          pushed) := by
        simp only [step, stYieldBrIndex, ready, pushOutgoingBits, count8, bitsNorm, if_true,
          Int.lt_irrefl, if_false, pushedEq, show (0 : Int) < 8 by decide,
          show BV.binaryTotal 8 .sub 8 8 = 0 by decide]
      rw [sent, show BV.norm 8 Encoder.YIELD_BR_INDEX = Encoder.YIELD_BR_INDEX by decide]
      obtain ⟨indexLength, bufferLength, bufferBytes, sizeNonneg, sizeLe, scanNonneg, lengthNonneg,
        lengthLe, scanLe, outgoingNonneg, outgoingLt, _, _, flagsRange, _, _,
        currentNonneg, currentLt, bitIndexOk, aligned, indexed⟩ := wf'
      refine ⟨⟨indexLength, bufferLength, bufferBytes, sizeNonneg, sizeLe, scanNonneg,
          lengthNonneg, lengthLe, scanLe, outgoingNonneg, outgoingLt, Int.le_refl 0,
          (by decide : (0 : Int) ≤ 8), flagsRange, (by decide : (0 : Int) ≤ 5),
          (by decide : (5 : Int) ≤ 9), currentNonneg, currentLt, bitIndexOk, aligned,
          fun _ => indexed (by dsimp only; rw [state]; decide)⟩,
        inputBytes, ?_, holds, yieldFlags_EncInvYieldBrIndex Encoder.YIELD_BR_INDEX rfl (by decide),
        symbols, symbolsOk,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, lengthPos, matchAt, expanded,
          Or.inr ⟨rfl, ?_⟩⟩))))⟩
      · intro value member
        rcases List.mem_append.1 member with member | member
        · exact outBytes value member
        · exact pushedBytes value member
      · have shifted : (e.matchPos - 1).toNat = e.matchPos.toNat - 1 := by omega
        change streamBits (out ++ pushed) ++
            encPendingBits { e with currentByte := current, bitIndex := bitIndex } = _
        rw [streamBits_append_EncInvYieldBrIndex, List.append_assoc, spec, ← List.append_assoc, written, shifted]
        simp
    · obtain ⟨indexLength, bufferLength, bufferBytes, sizeNonneg, sizeLe, scanNonneg, lengthNonneg,
        lengthLe, scanLe, _, _, _, _, flagsRange, _, _,
        currentNonneg, currentLt, bitIndexOk, aligned, indexed⟩ := wf
      have lengthBits : BV.binaryTotal 16 .sub e.matchLength 1 = e.matchLength - 1 :=
        sub16_eq_EncInvYieldBrIndex (by decide) lengthPos (by omega)
      have setUp : step = (Encoder.YIELD_BR_LENGTH,
          { e with outgoingBits := e.matchLength - 1, outgoingBitsCount := 4 }, []) := by
        simp only [step, stYieldBrIndex, ready, pushOutgoingBits, count0, if_true,
          Int.lt_irrefl, if_false, lengthBits, show ¬ (8 : Int) < 0 by decide]
      rw [setUp, show BV.norm 8 Encoder.YIELD_BR_LENGTH = Encoder.YIELD_BR_LENGTH by decide,
        List.append_nil]
      exact ⟨⟨indexLength, bufferLength, bufferBytes, sizeNonneg, sizeLe, scanNonneg,
          lengthNonneg, lengthLe, scanLe, (by omega : (0 : Int) ≤ e.matchLength - 1),
          (by omega : e.matchLength - 1 < 65536), (by decide : (0 : Int) ≤ 4),
          (by decide : (4 : Int) ≤ 8), flagsRange, (by decide : (0 : Int) ≤ 6),
          (by decide : (6 : Int) ≤ 9), currentNonneg, currentLt, bitIndexOk, aligned,
          fun _ => indexed (by rw [state]; decide)⟩,
        inputBytes, outBytes, holds, yieldFlags_EncInvYieldBrIndex Encoder.YIELD_BR_LENGTH rfl (by decide),
        symbols, symbolsOk,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, lengthPos, matchAt, expanded,
          Or.inl ⟨rfl, rfl, written⟩⟩)))))⟩

theorem norm_of_range_EncInvYieldBrLength {width : Nat} {value : Int}
    (low : 0 ≤ value) (high : value < 2 ^ width) : BV.norm width value = value := by
  rw [bvx_norm]; exact Int.emod_eq_of_lt low high

theorem streamBits_append_EncInvYieldBrLength (left right : List Int) :
    streamBits (left ++ right) = streamBits left ++ streamBits right := by
  simp [streamBits]

/-- The output grown by bytes of a byte string is a byte string. -/
theorem byteString_append_EncInvYieldBrLength {out pushed : List Int} (outBytes : ByteString out)
    (pushedBytes : ByteString pushed) : ByteString (out ++ pushed) := by
  intro value mem
  rcases List.mem_append.mp mem with mem | mem
  · exact outBytes value mem
  · exact pushedBytes value mem

theorem add16_eq_EncInvYieldBrLength {left right : Int} (leftLow : 0 ≤ left) (rightLow : 0 ≤ right)
    (high : left + right < 65536) : BV.binaryTotal 16 .add left right = left + right := by
  simp only [bvx_add, Int.reducePow]; omega

/-- The prefix of the virtual input up to `256 + position` is the initial window then the
first `position` input bytes. -/
theorem virtualInput_take_EncInvYieldBrLength (input : List Int) (position : Nat) :
    (virtualInput input).take (256 + position) = initialWindow ++ input.take position := by
  have windowLength : initialWindow.length = 256 := List.length_replicate
  rw [virtualInput, List.take_append, windowLength, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left]

/-- A back-reference that matches the input at the end of what the symbols produce extends
it by its length. -/
theorem expand_backref_EncInvYieldBrLength {input : List Int} {symbols : List Symbol}
    {position distance length : Nat} (expanded : expand symbols = input.take position)
    (matched : MatchAt input position distance length) :
    expand (symbols ++ [.backref distance length]) = input.take (position + length) := by
  have windowLength : initialWindow.length = 256 := List.length_replicate
  change (applyAll initialWindow (symbols ++ [.backref distance length])).drop 256 = _
  rw [applyAll, List.foldl_append, List.foldl_cons, List.foldl_nil, Symbol.apply]
  change (copyBack (applyAll initialWindow symbols) distance length).drop 256 = _
  rw [applyAll_initial, expanded, ← virtualInput_take_EncInvYieldBrLength,
    copyBack_match matched, Nat.add_assoc, virtualInput_take_EncInvYieldBrLength, ← windowLength,
    List.drop_left]

theorem encInv_yieldBrLength {input out : List Int} {base : Nat} {e : Enc} {count bufSize : Int}
    (inv : EncInv input out base e) (state : e.state = Encoder.YIELD_BR_LENGTH)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    let step := stYieldBrLength e count bufSize
    EncInv input (out ++ step.2.2) base { step.2.1 with state := BV.norm 8 step.1 } := by
  intro step
  unfold step stYieldBrLength
  cases ready : BV.relation 64 .ult count bufSize
  · simp only [Bool.false_eq_true, if_false, List.append_nil]
    rw [show BV.norm 8 Encoder.YIELD_BR_LENGTH = Encoder.YIELD_BR_LENGTH by decide, ← state]
    exact inv
  simp only [if_true]
  obtain ⟨wf, inputBytes, outBytes, holds, flagsInv, symbols, encSymbols, phase⟩ := inv
  have lengthPhase : 1 ≤ e.matchLength ∧
      MatchAt input (base + e.matchScanIndex.toNat) e.matchPos.toNat e.matchLength.toNat ∧
      expand symbols = input.take (base + e.matchScanIndex.toNat) ∧
      ((e.outgoingBitsCount = 4 ∧ e.outgoingBits = e.matchLength - 1 ∧
          streamBits out ++ (encPendingBits e) =
            symbolsBits symbols ++ false :: natBits 8 (e.matchPos.toNat - 1)) ∨
        (e.outgoingBitsCount = 0 ∧
          streamBits out ++ (encPendingBits e) =
            symbolsBits (symbols ++ [.backref e.matchPos.toNat e.matchLength.toNat]))) := by
    unfold EncPhase at phase
    simp only [state, Encoder.SEARCH, Encoder.NOT_FULL, Encoder.FILLED, Encoder.SAVE_BACKLOG,
      Encoder.FLUSH_BITS, Encoder.YIELD_TAG_BIT, Encoder.YIELD_LITERAL, Encoder.YIELD_BR_INDEX,
      Encoder.YIELD_BR_LENGTH, Encoder.DONE] at phase
    simpa using phase
  obtain ⟨lengthLow, matched, expanded, pending | flushed⟩ := lengthPhase
  · obtain ⟨countFour, bitsEq, written⟩ := pending
    have lengthHigh : e.matchLength ≤ 16 := wf.2.2.2.2.2.2.2.1
    obtain ⟨spec, -, pushedBytes, frame, wf'⟩ := pushBits_spec (count := 4)
      (bits := e.matchLength - 1) wf (by decide) ⟨by omega, by omega⟩
    have kept : (pushBits e 4 (e.matchLength - 1)).1.outgoingBitsCount = 4 := by
      rw [frame]
      exact countFour
    have sendLength : pushOutgoingBits e =
        (4, { (pushBits e 4 (e.matchLength - 1)).1 with outgoingBitsCount := 0 },
          (pushBits e 4 (e.matchLength - 1)).2) := by
      unfold pushOutgoingBits
      simp only [countFour, bitsEq, show ¬ (8 : Int) < 4 by decide, if_false,
        norm_of_range_EncInvYieldBrLength (width := 8) (value := e.matchLength - 1) (by omega) (by omega),
        show (0 : Int) < 4 by decide, if_true, kept]
      rfl
    rw [sendLength]
    dsimp only
    rw [if_pos (by decide : (0 : Int) < 4),
      show BV.norm 8 Encoder.YIELD_BR_LENGTH = Encoder.YIELD_BR_LENGTH by decide]
    generalize pushBits e 4 (e.matchLength - 1) = pushed at spec pushedBytes frame wf' ⊢
    obtain ⟨e', bytes⟩ := pushed
    dsimp only at spec pushedBytes frame wf' ⊢
    obtain ⟨currentByte, bitIndex, frame⟩ :
        ∃ currentByte bitIndex, e' = { e with currentByte := currentByte, bitIndex := bitIndex } :=
      ⟨_, _, frame⟩
    subst frame
    dsimp only at spec wf' ⊢
    refine ⟨?_, inputBytes, byteString_append_EncInvYieldBrLength outBytes pushedBytes, holds, ?_, symbols,
      encSymbols, ?_⟩
    · unfold EncWf IndexSound at wf' ⊢
      dsimp only at wf' ⊢
      obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, -, -, i14, -, -, i17, i18, i19,
        i20, sound⟩ := wf'
      exact ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, Int.le_refl 0, by decide, i14,
        by decide, by decide, i17, i18, i19, i20, fun _ => sound (by rw [state]; decide)⟩
    · unfold EncFlags at flagsInv ⊢
      rw [state] at flagsInv
      exact flagsInv
    · unfold encPendingBits at spec written
      unfold EncPhase encPendingBits
      dsimp only at spec ⊢
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, lengthLow, matched, expanded, Or.inr ⟨rfl, ?_⟩⟩)))))
      rw [streamBits_append_EncInvYieldBrLength, List.append_assoc, spec, ← List.append_assoc, written]
      simp only [symbolsBits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Symbol.bits, List.append_assoc, List.cons_append]
      congr 4
      omega
  · obtain ⟨countZero, written⟩ := flushed
    have sendNothing : pushOutgoingBits e = (0, e, []) := by
      unfold pushOutgoingBits
      simp [countZero]
    obtain ⟨indexLength, bufferLength, bufferBytes, sizeLow, sizeHigh, scanLow, lengthLow',
      lengthHigh, scanFits, bitsLow, bitsHigh, countLow, countHigh, flagsRange, stateLow,
      stateHigh, byteLow, byteHigh, bitIndex, byteAligned, sound⟩ := wf
    have indexSound : IndexSound e := sound (by rw [state]; decide)
    obtain ⟨distanceLow, distanceHigh, lengthTwo, lengthSixteen, -, -⟩ := id matched
    rw [sendNothing]
    dsimp only
    rw [if_neg (Int.lt_irrefl 0), List.append_nil,
      show BV.norm 8 Encoder.SEARCH = Encoder.SEARCH by decide, add16_eq_EncInvYieldBrLength scanLow lengthLow' (by omega)]
    dsimp only
    refine ⟨?_, inputBytes, outBytes, holds, ?_,
      symbols ++ [.backref e.matchPos.toNat e.matchLength.toNat], ?_, Or.inl ?_⟩
    · unfold EncWf
      dsimp only
      exact ⟨indexLength, bufferLength, bufferBytes, sizeLow, sizeHigh, by omega, Int.le_refl 0,
        by decide, by omega, bitsLow, bitsHigh, countLow, countHigh, flagsRange, by decide,
        by decide, byteLow, byteHigh, bitIndex, byteAligned, fun _ => indexSound⟩
    · unfold EncFlags
      dsimp only
      exact ⟨fun _ => by decide,
        fun done => by simp [Encoder.SEARCH, Encoder.FLUSH_BITS, Encoder.DONE] at done⟩
    · intro symbol member
      rcases List.mem_append.1 member with old | new
      · exact encSymbols symbol old
      · rw [List.mem_singleton.1 new]
        refine ⟨⟨distanceLow, distanceHigh, by omega, lengthSixteen⟩, ?_⟩
        intro distance length same
        cases same
        exact lengthTwo
    · dsimp only
      refine ⟨by decide, rfl, written, ?_⟩
      rw [expand_backref_EncInvYieldBrLength expanded matched]
      congr 1
      omega

theorem norm_eq_of_range_EncInvSaveBacklog {width : Nat} {value : Int} (nonnegative : 0 ≤ value)
    (below : value < (2 ^ width : Nat)) : BV.norm width value = value := by
  rw [bvx_norm]; exact Int.emod_eq_of_lt nonnegative (by exact_mod_cast below)

theorem norm8_range_EncInvSaveBacklog (value : Int) : 0 ≤ BV.norm 8 value ∧ BV.norm 8 value < 256 := by
  simp only [bvx_norm, Int.reducePow]; omega

/-- A 16-bit addition that does not wrap. -/
theorem add16_eq_EncInvSaveBacklog {left right : Int} (leftNonneg : 0 ≤ left) (rightNonneg : 0 ≤ right)
    (below : left + right < 65536) : BV.binaryTotal 16 .add left right = left + right := by
  simp only [bvx_add, Int.reducePow]; omega

/-- A 16-bit subtraction that does not wrap. -/
theorem sub16_eq_EncInvSaveBacklog {left right : Int} (rightRange : 0 ≤ right ∧ right ≤ left)
    (below : left < 65536) : BV.binaryTotal 16 .sub left right = left - right := by
  obtain ⟨_, _⟩ := rightRange
  simp only [bvx_sub, Int.reducePow]; omega

/-- A 64-bit subtraction that does not wrap. -/
theorem sub64_eq_EncInvSaveBacklog {left right : Int} (rightRange : 0 ≤ right ∧ right ≤ left)
    (below : left < 18446744073709551616) :
    BV.binaryTotal 64 .sub left right = left - right := by
  obtain ⟨_, _⟩ := rightRange
  simp only [bvx_sub, Int.reducePow]; omega

/-- `save_backlog` with no wrap-around: the buffer from `match_scan_index` moved
to the front, the scan index reset, the input size reduced. -/
theorem saveBacklog_eq_EncInvSaveBacklog {e : Enc} (scanNonneg : 0 ≤ e.matchScanIndex)
    (scanLe : e.matchScanIndex ≤ 256) :
    saveBacklog e =
      { e with
        buffer := writeBlock e.buffer 0
          (((e.buffer.drop e.matchScanIndex.toNat).take (512 - e.matchScanIndex).toNat).map
            (BV.norm 8)),
        matchScanIndex := 0,
        inputSize := BV.binaryTotal 16 .sub e.inputSize e.matchScanIndex } := by
  have remaining : BV.binaryTotal 16 .sub 256 e.matchScanIndex = 256 - e.matchScanIndex :=
    sub16_eq_EncInvSaveBacklog ⟨scanNonneg, scanLe⟩ (by omega)
  have shift : BV.binaryTotal 16 .add 256 (256 - e.matchScanIndex) = 512 - e.matchScanIndex :=
    by rw [add16_eq_EncInvSaveBacklog (by omega) (by omega) (by omega)]; omega
  have start : BV.binaryTotal 64 .sub 256 (256 - e.matchScanIndex) = e.matchScanIndex := by
    rw [sub64_eq_EncInvSaveBacklog (by omega) (by omega)]; omega
  simp only [saveBacklog, remaining, shift, start]

/-- The shifted buffer reads, below the moved length, the old buffer
`match_scan_index` further. -/
theorem getD_shifted_EncInvSaveBacklog {buffer : List Int} {scan : Nat} {j : Nat}
    (length_eq : buffer.length = 512) (bytes : ByteString buffer) (scanLe : scan ≤ 256)
    (inside : j < 512 - scan) :
    (writeBlock buffer 0 (((buffer.drop scan).take (512 - scan)).map (BV.norm 8))).getD j 0 =
      buffer.getD (scan + j) 0 := by
  have cellsLength : (((buffer.drop scan).take (512 - scan)).map (BV.norm 8)).length =
      512 - scan := by
    simp only [List.length_map, List.length_take, List.length_drop]; omega
  have inBuffer : scan + j < buffer.length := by omega
  simp only [writeBlock, Int.toNat_zero, List.take_zero, List.nil_append, Nat.zero_add,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]
  simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop,
    show j < 512 - scan from inside, if_true, List.getElem?_eq_getElem inBuffer, Option.map_some,
    Option.getD_some]
  have := bytes _ (List.getElem_mem inBuffer)
  exact norm_eq_of_range_EncInvSaveBacklog this.1 (by simpa using this.2)

/-- The shifted buffer is still 512 bytes. -/
theorem shifted_wf_EncInvSaveBacklog {buffer : List Int} {scan : Nat}
    (length_eq : buffer.length = 512) (bytes : ByteString buffer) (scanLe : scan ≤ 256) :
    (writeBlock buffer 0 (((buffer.drop scan).take (512 - scan)).map (BV.norm 8))).length = 512 ∧
      ByteString
        (writeBlock buffer 0 (((buffer.drop scan).take (512 - scan)).map (BV.norm 8))) := by
  have cellsLength : (((buffer.drop scan).take (512 - scan)).map (BV.norm 8)).length =
      512 - scan := by
    simp only [List.length_map, List.length_take, List.length_drop]; omega
  constructor
  · simp only [writeBlock, Int.toNat_zero, List.take_zero, List.nil_append, Nat.zero_add,
      List.length_append, cellsLength, List.length_drop]
    omega
  · intro value member
    simp only [writeBlock, Int.toNat_zero, List.take_zero, List.nil_append, Nat.zero_add,
      List.mem_append, List.mem_map] at member
    rcases member with ⟨original, _, rfl⟩ | member
    · exact norm8_range_EncInvSaveBacklog original
    · exact bytes value (List.mem_of_mem_drop member)

theorem encInv_saveBacklog {input out : List Int} {base : Nat} {e : Enc}
    (inv : EncInv input out base e) (state : e.state = Encoder.SAVE_BACKLOG) :
    EncInv input out (base + e.matchScanIndex.toNat)
      { saveBacklog e with state := BV.norm 8 Encoder.NOT_FULL } := by
  obtain ⟨wf, inputBytes, outBytes, ⟨sizeEq, holds⟩, ⟨finishing, flushing⟩, symbols,
    validSymbols, phase⟩ := inv
  obtain ⟨indexLength, bufferLength, bufferBytes, sizeNonneg, sizeLe, scanNonneg, lengthNonneg,
    lengthLe, scanLe, bitsNonneg, bitsLt, countNonneg, countLe, flagsRange, stateNonneg,
    stateLe, byteNonneg, byteLt, bitIndex, byteAligned, _⟩ := wf
  have scanLe256 : e.matchScanIndex ≤ 256 := by omega
  have notFinishing : e.flags = 0 := by
    rcases flagsRange with zero | one
    · exact zero
    · exact absurd state (finishing one).2
  have size : BV.binaryTotal 16 .sub e.inputSize e.matchScanIndex =
      e.inputSize - e.matchScanIndex := sub16_eq_EncInvSaveBacklog ⟨scanNonneg, by omega⟩ (by omega)
  have notFull : BV.norm 8 Encoder.NOT_FULL = Encoder.NOT_FULL := rfl
  have scanNat : ((512 - e.matchScanIndex).toNat) = 512 - e.matchScanIndex.toNat := by omega
  obtain ⟨shiftedLength, shiftedBytes⟩ :=
    shifted_wf_EncInvSaveBacklog (scan := e.matchScanIndex.toNat) bufferLength bufferBytes (by omega)
  have phase' : e.matchLength = 0 ∧ streamBits out ++ (encPendingBits e) = symbolsBits symbols ∧
      expand symbols = input.take (base + e.matchScanIndex.toNat) := by
    simp only [EncPhase, state] at phase
    rcases phase with ⟨_, lengthZero, written, expanded⟩ | ⟨stateEq, _⟩ | ⟨stateEq, _⟩ |
        ⟨stateEq, _⟩ | ⟨stateEq, _⟩ | ⟨stateEq, _⟩ | ⟨stateEq, _⟩ <;>
      first
        | exact ⟨lengthZero, written, expanded⟩
        | exact absurd stateEq (by decide)
  obtain ⟨lengthZero, written, expanded⟩ := phase'
  rw [saveBacklog_eq_EncInvSaveBacklog scanNonneg scanLe256]
  unfold EncInv EncWf BufferHolds EncFlags EncPhase encPendingBits
  dsimp only
  simp only [size, notFull, scanNat]
  refine ⟨?_, inputBytes, outBytes, ⟨?_, ?_⟩, ⟨?_, ?_⟩, symbols, validSymbols, ?_⟩
  · exact ⟨indexLength, shiftedLength, shiftedBytes, by omega, by omega, Int.le_refl 0,
      lengthNonneg, lengthLe, by omega, bitsNonneg, bitsLt, countNonneg, countLe,
      Or.inl notFinishing, by decide, by decide, byteNonneg, byteLt, bitIndex, byteAligned,
      fun range => absurd range.1 (by decide)⟩
  · push_cast; omega
  · intro j inside
    have readOld := holds (e.matchScanIndex.toNat + j) (by push_cast; omega)
    rw [getD_shifted_EncInvSaveBacklog bufferLength bufferBytes (by omega) (by omega), readOld, Nat.add_assoc]
  · intro one
    rw [notFinishing] at one
    exact absurd one (by decide)
  · intro stateEq
    rcases stateEq with stateEq | stateEq <;> exact absurd stateEq (by decide)
  · left
    refine ⟨by simp, lengthZero, ?_, ?_⟩
    · exact written
    · simpa using expanded

theorem encInv_advance {input out bytes : List Int} {base : Nat} {e next : Enc}
    {count bufSize : Int}
    (inv : EncInv input out base e) (advance : EncAdvance count bufSize e next bytes)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    ∃ base' : Nat, EncInv input (out ++ bytes) base' next := by
  cases advance with
  | filled state => exact ⟨base, by simpa using encInv_filled inv state⟩
  | search state matched => exact ⟨base, by simpa using encInv_search inv state matched⟩
  | yieldTagBit state => exact ⟨base, encInv_yieldTagBit inv state countRange⟩
  | yieldLiteral state => exact ⟨base, encInv_yieldLiteral inv state countRange⟩
  | yieldBrIndex state => exact ⟨base, encInv_yieldBrIndex inv state countRange⟩
  | yieldBrLength state => exact ⟨base, encInv_yieldBrLength inv state countRange⟩
  | saveBacklog state =>
    exact ⟨base + e.matchScanIndex.toNat, by simpa using encInv_saveBacklog inv state⟩

/-- A byte stream has 8 bits per byte. -/
theorem streamBits_length_EncInvBound (bytes : List Int) :
    (streamBits bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => simp [streamBits]
  | cons byte bytes ih =>
    simp only [streamBits, List.flatMap_cons, List.length_append] at ih ⊢
    simp [byteBits, ih]
    omega

/-- Whole symbols producing the first `k` bytes of `input` cost at most 9 bits
per byte produced. -/
theorem symbolsBits_take_bound_EncInvBound {input : List Int} {symbols : List Symbol} {k : Nat}
    (emitted : EncSymbols symbols) (hexp : expand symbols = input.take k) :
    (symbolsBits symbols).length ≤ 9 * min k input.length := by
  have h := symbolsBits_bound emitted
  rw [hexp, List.length_take] at h
  exact h

theorem encInv_bound {input out : List Int} {base : Nat} {e : Enc}
    (inv : EncInv input out base e) : 8 * out.length ≤ 9 * input.length + 7 := by
  obtain ⟨_, _, _, _, _, symbols, emitted, phase⟩ := inv
  have hout := streamBits_length_EncInvBound out
  have hpend : ∀ extra : List Bool,
      streamBits out ++ (encPendingBits e) = extra →
        8 * out.length ≤ extra.length := by
    intro extra h
    have := congrArg List.length h
    simp only [List.length_append] at this
    omega
  unfold EncPhase at phase
  rcases phase with ⟨_, _, hw, hexp⟩ | ⟨_, _, _, hw, hexp⟩ | ⟨_, _, _, hw, hexp⟩ |
      ⟨_, _, _, hw, hexp⟩ | ⟨_, _, hmatch, hexp, hrest⟩ | ⟨_, _, hmatch, hexp, hrest⟩ |
      ⟨_, hexp, padding, hw, hpad, _⟩
  · have := hpend _ hw
    have := symbolsBits_take_bound_EncInvBound emitted hexp
    omega
  · have := hpend _ hw
    have := symbolsBits_take_bound_EncInvBound emitted hexp
    omega
  · have := hpend _ hw
    have := symbolsBits_take_bound_EncInvBound emitted hexp
    omega
  · have := hpend _ hw
    have := symbolsBits_take_bound_EncInvBound emitted hexp
    simp only [List.length_append, List.length_singleton] at *
    omega
  · obtain ⟨_, _, _, _, hfit, _⟩ := hmatch
    have := symbolsBits_take_bound_EncInvBound emitted hexp
    rcases hrest with ⟨_, _, hw⟩ | ⟨_, hw⟩
    · have := hpend _ hw
      simp only [List.length_append, List.length_singleton] at *
      omega
    · have := hpend _ hw
      simp only [List.length_append, List.length_cons, natBits_length] at *
      omega
  · obtain ⟨_, _, _, _, hfit, _⟩ := hmatch
    have := symbolsBits_take_bound_EncInvBound emitted hexp
    rcases hrest with ⟨_, _, hw⟩ | ⟨_, hw⟩
    · have := hpend _ hw
      simp only [List.length_append, List.length_cons, natBits_length] at *
      omega
    · have := hpend _ hw
      simp only [symbolsBits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Symbol.bits, List.length_append, List.length_cons,
        natBits_length] at *
      omega
  · have := congrArg List.length hw
    have := symbolsBits_take_bound_EncInvBound emitted hexp
    simp only [List.length_append] at *
    omega

theorem encInv_decodes {input out : List Int} {base : Nat} {e : Enc}
    (inv : EncInv input out base e) (done : e.state = Encoder.DONE) : Decodes out input := by
  obtain ⟨-, -, hOut, ⟨hSize, -⟩, ⟨-, hFlags⟩, symbols, hSymbols, hPhase⟩ := inv
  have hScan := (hFlags (Or.inr done)).2
  -- Only the `DONE` disjunct of `EncPhase` is compatible with the state.
  have hDone : expand symbols = input.take (base + e.matchScanIndex.toNat) ∧
      ∃ padding : List Bool, streamBits out = symbolsBits symbols ++ padding ∧
        padding.length < 8 ∧ ∀ bit ∈ padding, bit = false := by
    unfold EncPhase at hPhase
    simp only [done] at hPhase
    rcases hPhase with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · simp [Encoder.DONE, Encoder.NOT_FULL, Encoder.FILLED, Encoder.SEARCH,
        Encoder.SAVE_BACKLOG, Encoder.FLUSH_BITS] at h
    all_goals first
      | exact h
      | simp [Encoder.DONE, Encoder.YIELD_TAG_BIT, Encoder.YIELD_LITERAL,
          Encoder.YIELD_BR_INDEX, Encoder.YIELD_BR_LENGTH] at h
  obtain ⟨hExpand, padding, hBits, hShort, hZero⟩ := hDone
  -- Whole symbols cover the whole input.
  have hAll : input.take (base + e.matchScanIndex.toNat) = input :=
    List.take_of_length_le (by omega)
  have hValid : ∀ symbol ∈ symbols, symbol.Valid := fun symbol h => (hSymbols symbol h).1
  have hDecode : decodeFrom (streamBits out) initialWindow =
      (initialWindow ++ input, padding) := by
    rw [hBits, decodeFrom_symbols hValid, applyAll_initial,
      hExpand, hAll]
    apply decodeFrom_short
    · intro rest h
      exact absurd (hZero true (by simp [h])) (by simp)
    · intro rest h
      have := congrArg List.length h
      simp at this
      omega
  have hlen : initialWindow.length = 256 := List.length_replicate
  refine ⟨hOut, ?_, ?_, ?_⟩ <;> simp only [decode, hDecode]
  · rw [← hlen, List.drop_left]
  · exact hShort
  · exact hZero

theorem encInv_finish {input out : List Int} {base : Nat} {e : Enc}
    (inv : EncInv input out base e) (notSaving : e.state ≠ Encoder.SAVE_BACKLOG) :
    let step := EncoderModel.finish e
    EncInv input out base step.2 ∧ step.2.flags = 1 ∧
      (step.1 = Encoder.FINISH_DONE ↔ e.state = Encoder.DONE) ∧
      step.2.state = (if e.state = Encoder.NOT_FULL then Encoder.FILLED else e.state) := by
  obtain ⟨wf, inputBytes, outBytes, holds, flagsOk, symbols, symbolsOk, phase⟩ := inv
  obtain ⟨index, bufferLength, bufferBytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
    scanBound, bitsLow, bitsHigh, countLow, countHigh, flags, stateLow, stateHigh, byteLow, byteHigh,
    bitIndex, byteAligned, indexSound⟩ := wf
  have orFlag : BV.binaryTotal 8 .or e.flags Encoder.FLAG_IS_FINISHING = 1 := by
    rcases flags with flags | flags <;> rw [flags] <;> decide
  by_cases waiting : e.state = Encoder.NOT_FULL
  · simp only [EncoderModel.finish, waiting, if_true, orFlag]
    refine ⟨⟨⟨index, bufferLength, bufferBytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
        scanBound, bitsLow, bitsHigh, countLow, countHigh, Or.inr rfl,
        (by decide : (0 : Int) ≤ Encoder.FILLED), (by decide : Encoder.FILLED ≤ (9 : Int)), byteLow,
        byteHigh, bitIndex, byteAligned,
        fun searching => absurd searching.1 (by decide : ¬Encoder.SEARCH ≤ Encoder.FILLED)⟩,
      inputBytes, outBytes, holds,
      ⟨fun _ => ⟨(by decide : Encoder.FILLED ≠ Encoder.NOT_FULL),
          (by decide : Encoder.FILLED ≠ Encoder.SAVE_BACKLOG)⟩,
        fun finishing => absurd finishing
          (by decide : ¬(Encoder.FILLED = Encoder.FLUSH_BITS ∨ Encoder.FILLED = Encoder.DONE))⟩,
      symbols, symbolsOk, ?_⟩, trivial, by decide, trivial⟩
    rcases phase with ⟨-, noMatch, written, expanded⟩ | ⟨state, -⟩ | ⟨state, -⟩ | ⟨state, -⟩ |
        ⟨state, -⟩ | ⟨state, -⟩ | ⟨state, -⟩
    · exact Or.inl ⟨Or.inr (Or.inl rfl), noMatch, written, expanded⟩
    all_goals rw [waiting] at state; exact absurd state (by decide)
  · simp only [EncoderModel.finish, waiting, if_false, orFlag]
    refine ⟨⟨⟨index, bufferLength, bufferBytes, sizeLow, sizeHigh, scanLow, lengthLow, lengthHigh,
        scanBound, bitsLow, bitsHigh, countLow, countHigh, Or.inr rfl, stateLow, stateHigh, byteLow,
        byteHigh, bitIndex, byteAligned, indexSound⟩,
      inputBytes, outBytes, holds,
      ⟨fun _ => ⟨waiting, notSaving⟩, fun finishing => ⟨rfl, (flagsOk.2 finishing).2⟩⟩,
      symbols, symbolsOk, phase⟩, trivial, ?_, trivial⟩
    by_cases done : e.state = Encoder.DONE
    · simp [done]
    · simp [done, Encoder.FINISH_DONE, Encoder.FINISH_MORE]

/-- The encoder with its state set to `DONE` or `FLUSH_BITS` stays well formed:
neither is a search state, so the index need not be sound. -/
theorem wf_with_final_state_EncInvFlush {e : Enc} (wf : EncWf e) {s : Int}
    (hs : s = Encoder.DONE ∨ s = Encoder.FLUSH_BITS) :
    EncWf { e with state := BV.norm 8 s } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, _⟩ := wf
  have norm : BV.norm 8 s = s := by rcases hs with rfl | rfl <;> decide
  simp only [EncWf, norm]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, h17, h18,
    h19, h20, ?_⟩ <;> rcases hs with rfl | rfl <;>
    simp [Encoder.DONE, Encoder.FLUSH_BITS, Encoder.SEARCH, Encoder.YIELD_BR_LENGTH]

/-- A partial byte (bit index below `0x80`) is its filled bits, then zero bits, fewer
than eight. -/
theorem partial_byte_EncInvFlush {current bitIndex : Int} (nonneg : 0 ≤ current)
    (below : current < 256) (index : EncBitIndex bitIndex) (low : current % (2 * bitIndex) = 0)
    (notEmpty : bitIndex ≠ 0x80) :
    ∃ padding : List Bool,
      byteBits current = (byteBits current).take (encBitsFilled bitIndex) ++ padding ∧
        padding.length < 8 ∧ ∀ bit ∈ padding, bit = false := by
  obtain ⟨shift, shiftBelow, rfl⟩ := index
  have lowNat : current.toNat % 2 ^ (shift + 1) = 0 := by
    have : (current.toNat : Int) % ((2 ^ (shift + 1) : Nat) : Int) = 0 := by
      rw [Int.toNat_of_nonneg nonneg]; push_cast; rw [Int.pow_succ, Int.mul_comm]; exact low
    exact_mod_cast this
  have zero : ∀ i, i < shift + 1 → current.toNat.testBit i = false := by
    intro i hi
    have := Nat.testBit_mod_two_pow current.toNat (shift + 1) i
    rw [lowNat] at this
    simpa [hi] using this.symm
  have filled : encBitsFilled (2 ^ shift) = 7 - shift := by
    rcases shift with _ | _ | _ | _ | _ | _ | _ | _ | shift
    all_goals first | decide | omega
  refine ⟨(byteBits current).drop (encBitsFilled (2 ^ shift)), (List.take_append_drop _ _).symm,
    ?_, ?_⟩
  all_goals
    rw [filled]
    rcases shift with _ | _ | _ | _ | _ | _ | _ | _ | shift
    all_goals first | omega | simp_all [byteBits]

/-- The 64-bit `i < n` of two `size_t` values is the integer comparison. -/
theorem ult64_EncInvFlush {left right : Int} (leftNonneg : 0 ≤ left)
    (leftBelow : left < 18446744073709551616) (rightNonneg : 0 ≤ right)
    (rightBelow : right < 18446744073709551616) :
    BV.relation 64 .ult left right = decide (left < right) := by
  simp only [bvx_ult, Int.reducePow, decide_eq_decide]; omega

theorem encInv_flush {input out : List Int} {base : Nat} {e : Enc} {count bufSize : Int}
    (inv : EncInv input out base e) (state : e.state = Encoder.FLUSH_BITS)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) (bufLimit : bufSize < 18446744073709551616) :
    let step := stFlushBitBuffer e count bufSize
    EncInv input (out ++ step.2.2) base { step.2.1 with state := BV.norm 8 step.1 } ∧
      (count < bufSize → BV.norm 8 step.1 = Encoder.DONE) := by
  intro step
  obtain ⟨wf, inputBytes, outBytes, holds, flags, symbols, symbolsOk, phase⟩ := inv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, byte0, byte1, index, low, -⟩ := id wf
  obtain ⟨finishing, scanned⟩ := flags.2 (.inl state)
  have flushing : e.matchLength = 0 ∧ streamBits out ++ (encPendingBits e) = symbolsBits symbols ∧
      expand symbols = input.take (base + e.matchScanIndex.toNat) := by
    unfold EncPhase at phase
    rcases phase with ⟨-, h⟩ | ⟨s, -⟩ | ⟨s, -⟩ | ⟨s, -⟩ | ⟨s, -⟩ | ⟨s, -⟩ | ⟨s, -⟩
    · exact h
    all_goals rw [state] at s; exact absurd s (by decide)
  obtain ⟨-, written, expanded⟩ := flushing
  have normDone : BV.norm 8 Encoder.DONE = Encoder.DONE := by decide
  /- The encoder done: `out'` is the whole stream. -/
  have done : ∀ out' : List Int, ByteString out' →
      (∃ padding : List Bool, streamBits out' = symbolsBits symbols ++ padding ∧
        padding.length < 8 ∧ ∀ bit ∈ padding, bit = false) →
      EncInv input out' base { e with state := Encoder.DONE } := by
    intro out' outBytes' padded
    refine ⟨by simpa [normDone] using wf_with_final_state_EncInvFlush wf (.inl rfl), inputBytes, outBytes',
      holds, ⟨fun _ => ⟨by simp [Encoder.DONE, Encoder.NOT_FULL],
        by simp [Encoder.DONE, Encoder.SAVE_BACKLOG]⟩, fun _ => ⟨finishing, scanned⟩⟩,
      symbols, symbolsOk, ?_⟩
    unfold EncPhase
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, expanded, padded⟩)))))
  simp only [step, stFlushBitBuffer]
  split
  · rename_i empty
    have pending : (encPendingBits e) = [] := by
      simp only [encPendingBits, empty, show encBitsFilled 0x80 = 0 from rfl, List.take_zero]
    rw [normDone]
    refine ⟨done _ (by simpa using outBytes) ⟨[], ?_, by simp, by simp⟩, fun _ => rfl⟩
    simpa [pending] using written
  · rename_i notEmpty
    split
    · rw [normDone]
      refine ⟨done _ ?_ ?_, fun _ => rfl⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact outBytes x hx
        · exact ⟨byte0, byte1⟩
      · obtain ⟨padding, split, short, zeros⟩ := partial_byte_EncInvFlush byte0 byte1 index low notEmpty
        refine ⟨padding, ?_, short, zeros⟩
        rw [← written]
        simp only [streamBits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] at split ⊢
        rw [split, encPendingBits, List.append_assoc]
    · rename_i notLt
      refine ⟨?_, fun lt => absurd ?_ notLt⟩
      · have norm : BV.norm 8 Encoder.FLUSH_BITS = Encoder.FLUSH_BITS := by decide
        simp only [List.append_nil, norm]
        have flushWf := wf_with_final_state_EncInvFlush (s := Encoder.FLUSH_BITS) wf (.inr rfl)
        rw [norm, ← state] at flushWf
        rw [← state]
        exact ⟨flushWf, inputBytes, outBytes, holds, flags, symbols, symbolsOk, phase⟩
      · rw [ult64_EncInvFlush countRange.1 (by omega) (by omega) bufLimit]; simpa using lt

/-- A cell of `List.replicate n 0` is `0`; `simp` must not unfold the 512-cell
literal (`List.reduceReplicate`). -/
theorem getD_replicate_zero_EncInvReset (n j : Nat) : (List.replicate n (0 : Int)).getD j 0 = 0 := by
  simp [-List.reduceReplicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem encInv_reset {e : Enc} (index : e.index.length = 512) :
    EncInv [] [] 0 (EncoderModel.reset e) := by
  refine ⟨?_, by simp [ByteString], by simp [ByteString], ?_, ?_, [], by simp [EncSymbols], ?_⟩
  · refine ⟨index, List.length_replicate .., fun value mem => ?_, ?_⟩
    · rw [List.eq_of_mem_replicate mem]
      decide
    · simp [-List.reduceReplicate, reset, Encoder.NOT_FULL, Encoder.SEARCH]
      exact ⟨7, by omega, rfl⟩
  · refine ⟨by simp [-List.reduceReplicate, reset], fun j _ => ?_⟩
    simp only [reset, virtualInput, initialWindow, List.append_nil, getD_replicate_zero_EncInvReset]
  · simp [-List.reduceReplicate, EncFlags, reset, Encoder.NOT_FULL, Encoder.SAVE_BACKLOG,
      Encoder.FLUSH_BITS, Encoder.DONE]
  · left
    refine ⟨Or.inl rfl, rfl, ?_, ?_⟩
    · have filled : encBitsFilled 128 = 0 := by decide
      simp [-List.reduceReplicate, streamBits, symbolsBits, encPendingBits, filled, reset]
    · simp [-List.reduceReplicate, expand, applyAll, initialWindow]

/-- The encoder with its state set to `DONE` or `FLUSH_BITS` stays well formed:
neither is a search state, so the index need not be sound. -/
theorem wf_with_final_state_FlushWf {e : Enc} (wf : EncWf e) {s : Int}
    (hs : s = Encoder.DONE ∨ s = Encoder.FLUSH_BITS) :
    EncWf { e with state := BV.norm 8 s } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, _⟩ := wf
  have norm : BV.norm 8 s = s := by rcases hs with rfl | rfl <;> decide
  simp only [EncWf, norm]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, h17, h18,
    h19, h20, ?_⟩ <;> rcases hs with rfl | rfl <;>
    simp [Encoder.DONE, Encoder.FLUSH_BITS, Encoder.SEARCH, Encoder.YIELD_BR_LENGTH]

theorem flush_wf {e : Enc} {count bufSize : Int} (wf : EncWf e)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) :
    let step := stFlushBitBuffer e count bufSize
    EncWf { step.2.1 with state := BV.norm 8 step.1 } ∧ count + step.2.2.length ≤ bufSize ∧
      ByteString step.2.2 ∧ step.2.1.flags = e.flags := by
  intro step
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, byte0, byte1, -⟩ := id wf
  simp only [step, stFlushBitBuffer]
  split
  · exact ⟨wf_with_final_state_FlushWf wf (.inl rfl), by simp; omega, by simp [ByteString], rfl⟩
  · split
    · rename_i ult
      have lt : count < bufSize := by
        rcases Int.lt_or_eq_of_le countRange.2 with h | h
        · exact h
        · subst h; simp [bvx_ult] at ult
      exact ⟨wf_with_final_state_FlushWf wf (.inl rfl), by simp; omega,
        by simp [ByteString, byte0, byte1], rfl⟩
    · exact ⟨wf_with_final_state_FlushWf wf (.inr rfl), by simp; omega, by simp [ByteString], rfl⟩

theorem encInv_run {bufSize : Int} {e final : Enc} {pushed finalPushed : List Int} {result : Int}
    (run : EncRun bufSize e pushed final finalPushed result)
    {input out : List Int} {base : Nat}
    (inv : EncInv input (out ++ pushed) base e) (pushedRange : (pushed.length : Int) ≤ bufSize)
    (bufLimit : bufSize < 18446744073709551616)
    (room : 9 * (input.length : Int) + 7 < 8 * (out.length + bufSize)) :
    result = Encoder.POLL_EMPTY ∧
      ∃ base' : Nat, EncInv input (out ++ finalPushed) base' final ∧
        (final.state = Encoder.NOT_FULL ∨ final.state = Encoder.DONE) ∧ final.flags = e.flags := by
  induction run generalizing base with
  | notFull state => exact ⟨rfl, base, inv, .inl state, rfl⟩
  | done state => exact ⟨rfl, base, inv, .inr state, rfl⟩
  | @flush e pushed state =>
    have bound := encInv_bound inv
    simp only [List.length_append] at bound
    have lt : (pushed.length : Int) < bufSize := by omega
    have countRange : 0 ≤ (pushed.length : Int) ∧ (pushed.length : Int) ≤ bufSize :=
      ⟨by omega, pushedRange⟩
    obtain ⟨inv', isDone⟩ := encInv_flush inv state countRange bufLimit
    obtain ⟨-, -, -, flags⟩ := flush_wf inv.1 countRange
    refine ⟨rfl, base, by simpa using inv', .inr (isDone lt), flags⟩
  | @more e pushed next bytes advance same full =>
    obtain ⟨base', inv'⟩ := encInv_advance inv advance ⟨by omega, pushedRange⟩
    have bound := encInv_bound inv'
    simp only [List.length_append] at bound full
    omega
  | @step e pushed next bytes final finalPushed result advance _ _ ih =>
    have countRange : 0 ≤ (pushed.length : Int) ∧ (pushed.length : Int) ≤ bufSize :=
      ⟨by omega, pushedRange⟩
    obtain ⟨base', inv'⟩ := encInv_advance inv advance countRange
    obtain ⟨-, fits, -, flags⟩ := encAdvance_wf inv.1 advance countRange
    rw [List.append_assoc] at inv'
    obtain ⟨res, base'', invFinal, state, flagsFinal⟩ :=
      ih inv' (by simp only [List.length_append]; push_cast; omega)
    exact ⟨res, base'', invFinal, state, flagsFinal.trans flags⟩

theorem norm_eq_of_range_EncInvSink {width : Nat} {value : Int} (nonnegative : 0 ≤ value)
    (below : value < (2 ^ width : Nat)) : BV.norm width value = value := by
  rw [bvx_norm]; exact Int.emod_eq_of_lt nonnegative (by exact_mod_cast below)

/-- A 16-bit addition that does not wrap. -/
theorem add16_eq_EncInvSink {left right : Int} (leftNonneg : 0 ≤ left) (rightNonneg : 0 ≤ right)
    (below : left + right < 65536) : BV.binaryTotal 16 .add left right = left + right := by
  simp only [bvx_add, Int.reducePow]; omega

/-- A 16-bit subtraction that does not wrap. -/
theorem sub16_eq_EncInvSink {left right : Int} (rightRange : 0 ≤ right ∧ right ≤ left)
    (below : left < 65536) : BV.binaryTotal 16 .sub left right = left - right := by
  obtain ⟨_, _⟩ := rightRange
  simp only [bvx_sub, Int.reducePow]; omega

theorem ult64_iff_EncInvSink {left right : Int} (leftRange : 0 ≤ left ∧ left < 18446744073709551616)
    (rightRange : 0 ≤ right ∧ right < 18446744073709551616) :
    BV.relation 64 .ult left right = true ↔ left < right := by
  change decide ((BitVec.ofInt 64 left).toNat < (BitVec.ofInt 64 right).toNat) = true ↔ _
  simp only [BitVec.toNat_ofInt, show ((2 ^ 64 : Nat) : Int) = 18446744073709551616 from rfl,
    decide_eq_true_eq, Int.emod_eq_of_lt leftRange.1 leftRange.2,
    Int.emod_eq_of_lt rightRange.1 rightRange.2]
  omega

theorem getD_writeBlock_inside_EncInvSink {contents cells : List Int} {base : Int} {offset : Nat}
    (fits : base.toNat + cells.length ≤ contents.length) (inside : offset < cells.length) :
    (writeBlock contents base cells).getD (base.toNat + offset) 0 = cells.getD offset 0 := by
  have prefixLength : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  simp only [writeBlock, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), prefixLength, Nat.add_sub_cancel_left,
    List.getElem?_append_left inside]

theorem getD_writeBlock_below_EncInvSink {contents cells : List Int} {base : Int} {address : Nat}
    (fits : base.toNat + cells.length ≤ contents.length) (below : address < base.toNat) :
    (writeBlock contents base cells).getD address 0 = contents.getD address 0 := by
  simp only [writeBlock, List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_left (by simp only [List.length_take]; omega),
    List.getElem?_take_of_lt below]

theorem writeBlock_length_EncInvSink {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem byteString_writeBlock_EncInvSink {contents cells : List Int} {base : Int}
    (old : ByteString contents) (new : ByteString cells) :
    ByteString (writeBlock contents base cells) := by
  intro value member
  simp only [writeBlock, List.mem_append] at member
  rcases member with (member | member) | member
  · exact old value (List.mem_of_mem_take member)
  · exact new value member
  · exact old value (List.mem_of_mem_drop member)

/-- `n` bytes of `source` appended to the input area of a waiting encoder, its
state left waiting or made full: the invariant holds of the input extended by
them. -/
theorem encInv_append_EncInvSink {input out source : List Int} {base : Nat} {e : Enc} {n : Int}
    {state : Int} (inv : EncInv input out base e) (notFull : e.state = Encoder.NOT_FULL)
    (flags : e.flags = 0) (bytes : ByteString source) (nonneg : 0 ≤ n)
    (room : e.inputSize + n ≤ 256) (available : n ≤ source.length)
    (waiting : state = Encoder.NOT_FULL ∨ state = Encoder.FILLED) :
    EncInv (input ++ source.take n.toNat) out base
      { e with buffer := writeBlock e.buffer (256 + e.inputSize) (source.take n.toNat),
               inputSize := e.inputSize + n, state := state } := by
  obtain ⟨wf, inputBytes, outBytes, ⟨baseSize, holds⟩, _, symbols, symbolsOk, phase⟩ := inv
  obtain ⟨indexLength, bufferLength, bufferBytes, sizeNonneg, sizeLe, scanNonneg, lengthNonneg,
    lengthLe, scanLe, outgoingNonneg, outgoingLt, countNonneg, countLe, _, _, _,
    currentNonneg, currentLt, bitIndex, aligned, _⟩ := wf
  have takenLength : (source.take n.toNat).length = n.toNat := by
    simp only [List.length_take]; omega
  have fits : (256 + e.inputSize).toNat + (source.take n.toNat).length ≤ e.buffer.length := by
    rw [takenLength, bufferLength]; omega
  have takenBytes : ByteString (source.take n.toNat) :=
    fun value member => bytes value (List.mem_of_mem_take member)
  have stateRange : 0 ≤ state ∧ state ≤ 9 ∧ state < Encoder.SEARCH := by
    rcases waiting with rfl | rfl <;> decide
  rcases phase with ⟨_, matchZero, written, expanded⟩ | ⟨wrong, _⟩ | ⟨wrong, _⟩ | ⟨wrong, _⟩ |
      ⟨wrong, _⟩ | ⟨wrong, _⟩ | ⟨wrong, _⟩ <;>
    try (rw [notFull] at wrong; exact absurd wrong (by decide))
  refine ⟨?wf, ?inputBytes, outBytes, ⟨?size, ?holds⟩, ⟨?set, ?done⟩, symbols, symbolsOk,
    Or.inl ⟨?phaseState, matchZero, written, ?expanded⟩⟩ <;> try dsimp only
  case wf =>
    unfold EncWf
    dsimp only
    refine ⟨indexLength, ?_, byteString_writeBlock_EncInvSink bufferBytes takenBytes, by omega, room,
      scanNonneg, lengthNonneg, lengthLe, by omega, outgoingNonneg, outgoingLt, countNonneg,
      countLe, Or.inl flags, stateRange.1, stateRange.2.1, currentNonneg, currentLt, bitIndex,
      aligned, fun searching => absurd searching.1 (by omega)⟩
    rw [writeBlock_length_EncInvSink fits, bufferLength]
  case inputBytes =>
    intro value member
    rcases List.mem_append.1 member with member | member
    · exact inputBytes value member
    · exact takenBytes value member
  case size => simp only [List.length_append, takenLength]; omega
  case set =>
    intro set
    rw [flags] at set
    exact absurd set (by decide)
  case done =>
    intro done
    rcases waiting with rfl | rfl <;> rcases done with done | done <;>
      exact absurd done (by decide)
  case phaseState =>
    rcases waiting with waiting | waiting
    · exact Or.inl waiting
    · exact Or.inr (Or.inl waiting)
  case expanded =>
    rw [List.take_append_of_le_length (by omega)]
    exact expanded
  case holds =>
    intro j below
    have extended : virtualInput (input ++ source.take n.toNat) =
        virtualInput input ++ source.take n.toNat := by
      simp only [virtualInput, List.append_assoc]
    have virtualLength : (virtualInput input).length = 256 + input.length := by
      simp only [virtualInput, initialWindow, List.length_append, List.length_replicate]
    rw [extended]
    by_cases old : (j : Int) < 256 + e.inputSize
    · rw [getD_writeBlock_below_EncInvSink fits (by omega), holds j old, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, j = (256 + e.inputSize).toNat + k :=
        ⟨j - (256 + e.inputSize).toNat, by omega⟩
      rw [getD_writeBlock_inside_EncInvSink fits (by omega), List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), virtualLength]
      congr 2
      omega

theorem encInv_sink {input out source : List Int} {base : Nat} {e : Enc} {size : Int}
    (inv : EncInv input out base e) (notFull : e.state = Encoder.NOT_FULL) (flags : e.flags = 0)
    (bytes : ByteString source) (length : (source.length : Int) = size) (positive : 1 ≤ size)
    (fits : FitsSize size) :
    let step := EncoderModel.sink e source size
    step.1 = Encoder.SINK_OK ∧
      ∃ count : Int, step.2.2 = some count ∧ 0 ≤ count ∧ count ≤ size ∧
        EncInv (input ++ source.take count.toNat) out base step.2.1 ∧ step.2.1.flags = 0 ∧
        (step.2.1.state = Encoder.NOT_FULL ∨ step.2.1.state = Encoder.FILLED) ∧
        (count < size → step.2.1.state = Encoder.FILLED) := by
  intro step
  obtain ⟨_, _, _, sizeNonneg, sizeLe, _⟩ := inv.1
  have notFinishing : BV.binaryTotal 8 .and e.flags Encoder.FLAG_IS_FINISHING = 0 := by
    rw [flags]; rfl
  have offset : BV.binaryTotal 16 .add 256 e.inputSize = 256 + e.inputSize :=
    add16_eq_EncInvSink (by decide) sizeNonneg (by omega)
  have rem : BV.binaryTotal 16 .sub 256 e.inputSize = 256 - e.inputSize :=
    sub16_eq_EncInvSink ⟨sizeNonneg, sizeLe⟩ (by decide)
  have unchanged : ∀ k, (source.take k).map (BV.norm 8) = source.take k := fun k => by
    rw [List.map_congr_left (g := id) (fun value member => by
      have byte := bytes value (List.mem_of_mem_take member)
      exact norm_eq_of_range_EncInvSink byte.1 (by simpa using byte.2)), List.map_id]
  have compare :
      BV.relation 64 .ult (256 - e.inputSize) size = decide (256 - e.inputSize < size) := by
    rw [Bool.eq_iff_iff, ult64_iff_EncInvSink ⟨by omega, by omega⟩ fits, decide_eq_true_iff]
  have wrapped : ¬ 256 - e.inputSize < size → BV.norm 16 size = size := by
    intro notBelow
    exact norm_eq_of_range_EncInvSink (by omega) (show size < (65536 : Nat) by omega)
  simp only [step, EncoderModel.sink, notFinishing, notFull, offset, rem, unchanged,
    ne_eq, not_true_eq_false, if_false]
  generalize taken : (if BV.relation 64 .ult (256 - e.inputSize) size = true then 256 - e.inputSize
    else BV.norm 16 size) = n
  have range : 0 ≤ n ∧ n ≤ 256 - e.inputSize ∧ n ≤ size ∧ (n < size → n = 256 - e.inputSize) := by
    rw [compare] at taken
    by_cases below : 256 - e.inputSize < size
    · rw [if_pos (decide_eq_true below)] at taken; omega
    · rw [if_neg (by simpa using below), wrapped below] at taken; omega
  rw [add16_eq_EncInvSink sizeNonneg range.1 (by omega)]
  refine ⟨trivial, n, rfl, range.1, range.2.2.1, ?_⟩
  by_cases full : n = 256 - e.inputSize
  · rw [if_pos full]
    exact ⟨encInv_append_EncInvSink inv notFull flags bytes range.1 (by omega) (by omega) (Or.inr rfl),
      flags, Or.inr rfl, fun _ => rfl⟩
  · rw [if_neg full]
    exact ⟨encInv_append_EncInvSink inv notFull flags bytes range.1 (by omega) (by omega) (Or.inl rfl),
      flags, Or.inl rfl, fun short => absurd (range.2.2.2 short) full⟩

end EncFactsSection
end HS
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs
namespace MainProof

def cSink : Cmd :=
  ("rv" ::= CALL "heatshrink_encoder_sink" [G "rt_hse", G "rt_source" + G "rt_sunk",
    BV.sub 64 (G "rt_source_len") (G "rt_sunk"), G "rt_count_ptr"] ;;
   G "rt_res" ::= V "rv")

def cPollBody : Cmd :=
  ("rv" ::= CALL "heatshrink_encoder_poll" [G "rt_hse", G "rt_compressed" + G "rt_polled",
    BV.sub 64 (G "rt_compressed_cap") (G "rt_polled"), G "rt_count_ptr"] ;;
   G "rt_res" ::= V "rv") ;;
  G "rt_polled" ::= BV.add 64 (G "rt_polled") (A "mem" (G "rt_count_ptr"))

def cPollLoop : Cmd := WHILE (G "rt_res" ==? 1) cPollBody

def cFinish1 : Cmd :=
  WHEN (BV.eq 64 (G "rt_sunk") (G "rt_source_len")) (
    "rv" ::= CALL "heatshrink_encoder_finish" [G "rt_hse"] ;;
    G "rt_res" ::= V "rv")

def cClose : Cmd :=
  WHEN (G "rt_res" !=? 0) (G "rt_ok" ::= 0) ;;
  WHEN (BV.eq 64 (G "rt_sunk") (G "rt_source_len")) (
    ("rv" ::= CALL "heatshrink_encoder_finish" [G "rt_hse"] ;;
     G "rt_res" ::= V "rv") ;;
    WHEN (G "rt_res" !=? 0) (G "rt_ok" ::= 0))

def cCount : Cmd := G "rt_sunk" ::= BV.add 64 (G "rt_sunk") (A "mem" (G "rt_count_ptr"))

def cElse : Cmd := cCount ;; cFinish1 ;; G "rt_res" ::= 1 ;; cPollLoop ;; cClose

def cBody : Cmd := cSink ;; IF (G "rt_res" <? 0) (G "rt_ok" ::= 0) cElse

def cGuard : BExpr := BV.ult 64 (G "rt_sunk") (G "rt_source_len") &&? G "rt_ok" ==? 1

def cLoop : Cmd := WHILE cGuard cBody

def cPhase : Cmd :=
  CALL "heatshrink_encoder_reset" [G "rt_hse"] ;;
  G "rt_sunk" ::= BV.lit 64 0 ;;
  G "rt_polled" ::= BV.lit 64 0 ;;
  cLoop ;;
  G "rt_compressed_len" ::= G "rt_polled"

def dSink : Cmd :=
  ("rv" ::= CALL "heatshrink_decoder_sink" [G "rt_hsd", G "rt_compressed" + G "rt_sunk",
    BV.sub 64 (G "rt_compressed_len") (G "rt_sunk"), G "rt_count_ptr"] ;;
   G "rt_res" ::= V "rv")

def dPollBody : Cmd :=
  ("rv" ::= CALL "heatshrink_decoder_poll" [G "rt_hsd", G "rt_output" + G "rt_polled",
    BV.sub 64 (G "rt_output_cap") (G "rt_polled"), G "rt_count_ptr"] ;;
   G "rt_res" ::= V "rv") ;;
  G "rt_polled" ::= BV.add 64 (G "rt_polled") (A "mem" (G "rt_count_ptr"))

def dPollLoop : Cmd := WHILE (G "rt_res" ==? 1) dPollBody

def dCount : Cmd := G "rt_sunk" ::= BV.add 64 (G "rt_sunk") (A "mem" (G "rt_count_ptr"))

def dElse : Cmd := dCount ;; G "rt_res" ::= 1 ;; dPollLoop ;; WHEN (G "rt_res" !=? 0) (G "rt_ok" ::= 0)

def dBody : Cmd := dSink ;; IF (G "rt_res" <? 0) (G "rt_ok" ::= 0) dElse

def dGuard : BExpr := BV.ult 64 (G "rt_sunk") (G "rt_compressed_len") &&? G "rt_ok" ==? 1

def dLoop : Cmd := WHILE dGuard dBody

def dFinish : Cmd :=
  ("rv" ::= CALL "heatshrink_decoder_finish" [G "rt_hsd"] ;;
   G "rt_res" ::= V "rv") ;;
  WHEN (G "rt_res" !=? 0) (G "rt_ok" ::= 0) ;;
  G "rt_output_len" ::= G "rt_polled"

theorem main_eq : roundTripProgramMain =
    (CALL "arena_reset" [G "rt_arena_base"] ;;
    G "rt_ok" ::= 1 ;;
    cPhase ;;
    CALL "heatshrink_decoder_reset" [G "rt_hsd"] ;;
    G "rt_sunk" ::= BV.lit 64 0 ;;
    G "rt_polled" ::= BV.lit 64 0 ;;
    dLoop ;;
    dFinish) := rfl

/-- Normal exits whose globals satisfy `Q`; `main` never returns. -/
def okG (Q : GlobalState → Prop) : Exit → Prop
  | .ok τ => Q τ.glob
  | .ret _ _ => False

def Step (P Q : GlobalState → Prop) (c : Cmd) : Prop :=
  ∀ σ : State, P σ.glob → WpD PT CT c (okG Q) σ

theorem Step.seq {P M Q : GlobalState → Prop} {c1 c2 : Cmd} (h1 : Step P M c1) (h2 : Step M Q c2) :
    Step P Q (c1 ;; c2) := by
  intro σ hσ
  refine WpD.seq (fun τ => M τ.glob) ((h1 σ hσ).conseq ?_) (fun τ hτ => h2 τ hτ)
  intro e he
  cases e with
  | ok τ => exact he
  | ret mv τ => exact he.elim

theorem Step.pre {P P' Q : GlobalState → Prop} {c : Cmd} (hp : ∀ γ, P' γ → P γ) (h : Step P Q c) :
    Step P' Q c := fun σ hσ => h σ (hp _ hσ)

theorem Step.post {P Q Q' : GlobalState → Prop} {c : Cmd} (h : Step P Q c) (hq : ∀ γ, Q γ → Q' γ) :
    Step P Q' c := by
  intro σ hσ
  refine (h σ hσ).conseq ?_
  intro e he
  cases e with
  | ok τ => exact hq _ he
  | ret mv τ => exact he.elim

theorem Step.none {Q : GlobalState → Prop} {c : Cmd} : Step (fun _ => False) Q c :=
  fun _ h => h.elim

theorem Step.ite {P P1 P2 Q : GlobalState → Prop} {b : BExpr} {c1 c2 : Cmd}
    (hb : ∀ σ : State, P σ.glob → ∃ bv, evalBExpr b σ = .ok bv ∧
      (bv = true → P1 σ.glob) ∧ (bv = false → P2 σ.glob))
    (h1 : Step P1 Q c1) (h2 : Step P2 Q c2) : Step P Q (.ite b c1 c2) := by
  intro σ hσ
  obtain ⟨bv, hbv, ht, hf⟩ := hb σ hσ
  cases bv with
  | true => exact WpD.ite_true hbv (h1 σ (ht rfl))
  | false => exact WpD.ite_false hbv (h2 σ (hf rfl))

theorem Step.loop {I B Q : GlobalState → Prop} {b : BExpr} {c : Cmd}
    (hb : ∀ σ : State, I σ.glob → ∃ bv, evalBExpr b σ = .ok bv ∧
      (bv = true → B σ.glob) ∧ (bv = false → Q σ.glob))
    (h : Step B I c) : Step I Q (.whileDo b c) := by
  intro σ hσ
  refine WpD.whileDo (fun τ => I τ.glob) hσ (fun τ hτ => ?_) (fun τ hτ hbt => ?_)
    (fun τ hτ hbf => ?_)
  · obtain ⟨bv, hbv, -⟩ := hb τ hτ
    exact ⟨bv, hbv⟩
  · obtain ⟨bv, hbv, ht, -⟩ := hb τ hτ
    rw [hbt] at hbv; cases hbv
    refine (h τ (ht rfl)).conseq ?_
    intro e he
    cases e with
    | ok τ' => exact he
    | ret mv τ' => exact he.elim
  · obtain ⟨bv, hbv, -, hf⟩ := hb τ hτ
    rw [hbf] at hbv; cases hbv
    exact hf rfl

theorem Step.gassign {P Q : GlobalState → Prop} {x : GVar} {e : Expr}
    (h : ∀ σ : State, P σ.glob → ∃ v, evalExpr e σ = .ok v ∧ Q (Globals.setVar σ.glob x v)) :
    Step P Q (.gassign x e) := by
  intro σ hσ
  obtain ⟨v, hv, hq⟩ := h σ hσ
  exact WpD.gassign hv hq

theorem wp_ext {c c4 : Cmd} {Q R : GlobalState → Prop} {σ : State}
    (h : WpD PT CT c (okG Q) σ) (k : Step Q R c4) : WpD PT CT (c ;; c4) (okG R) σ := by
  refine WpD.seq (fun τ => Q τ.glob) (h.conseq ?_) (fun τ hτ => k τ hτ)
  intro e he
  cases e with
  | ok τ => exact he
  | ret mv τ => exact he.elim

theorem wp_ext_right {c1 c2 c2' : Cmd} {Q R : GlobalState → Prop} {σ : State}
    (h : WpD PT CT (c1 ;; c2) (okG Q) σ)
    (k : ∀ τ, WpD PT CT c2 (okG Q) τ → WpD PT CT c2' (okG R) τ) :
    WpD PT CT (c1 ;; c2') (okG R) σ := by
  cases h with
  | seq M h1 h2 =>
    refine WpD.seq M (h1.conseq ?_) (fun τ hτ => k τ (h2 τ hτ))
    intro e he
    cases e with
    | ok τ => exact he
    | ret mv τ => exact he.elim

theorem Step.snoc2 {P Q R : GlobalState → Prop} {c1 c2 c3 : Cmd} (h : Step P Q (c1 ;; c2))
    (k : Step Q R c3) : Step P R (c1 ;; c2 ;; c3) :=
  fun σ hσ => wp_ext_right (h σ hσ) (fun _ h' => wp_ext h' k)

theorem Step.snoc3 {P Q R : GlobalState → Prop} {c1 c2 c3 c4 : Cmd} (h : Step P Q (c1 ;; c2 ;; c3))
    (k : Step Q R c4) : Step P R (c1 ;; c2 ;; c3 ;; c4) :=
  fun σ hσ => wp_ext_right (h σ hσ) (fun _ h' => wp_ext_right h' (fun _ h'' => wp_ext h'' k))

theorem Step.exists {α : Type} {P : α → GlobalState → Prop} {Q : GlobalState → Prop} {c : Cmd}
    (h : ∀ a, Step (P a) Q c) : Step (fun γ => ∃ a, P a γ) Q c :=
  fun σ ⟨a, ha⟩ => h a σ ha

theorem setVar_vars_same (γ : GlobalState) (x : GVar) (v : Int) : (Globals.setVar γ x v).vars x = v := by
  simp [Globals.setVar, Lib.upd_apply]

theorem setVar_vars_other {γ : GlobalState} {x y : GVar} {v : Int} (h : y ≠ x) :
    (Globals.setVar γ x v).vars y = γ.vars y := by
  simp [Globals.setVar, Lib.upd_apply, h]

theorem memory_setVar (γ : GlobalState) (x : GVar) (v : Int) :
    memory (Globals.setVar γ x v) = memory γ := rfl

theorem region_setVar (γ : GlobalState) (x : GVar) (v b l : Int) :
    region (Globals.setVar γ x v) b l = region γ b l := rfl

theorem cell_setVar (γ : GlobalState) (x : GVar) (v a : Int) :
    cell (Globals.setVar γ x v) a = cell γ a := rfl

theorem encOf_setVar (γ : GlobalState) (x : GVar) (v a : Int) :
    encOf (Globals.setVar γ x v) a = encOf γ a := rfl

theorem decOf_setVar (γ : GlobalState) (x : GVar) (v a : Int) :
    decOf (Globals.setVar γ x v) a = decOf γ a := rfl

theorem withMemory_vars' (γ : GlobalState) (c : List Int) : (withMemory γ c).vars = γ.vars := rfl

def sourceBytes (γ0 : GlobalState) : List Int :=
  region γ0 (γ0.vars "rt_source") (γ0.vars "rt_source_len")

def fixedVars : List GVar :=
  ["mem_cap", "rt_arena_base", "rt_hse", "rt_hsd", "rt_source", "rt_source_len",
    "rt_compressed", "rt_compressed_cap", "rt_output", "rt_output_cap", "rt_count_ptr"]

def Frame (γ0 γ : GlobalState) : Prop :=
  roundTripPre γ0 ∧ (∀ x ∈ fixedVars, γ.vars x = γ0.vars x) ∧
    γ.vars "heap_top" = γ0.vars "rt_arena_base" ∧
    (memory γ).length = (memory γ0).length ∧
    region γ (γ0.vars "rt_source") (γ0.vars "rt_source_len") = sourceBytes γ0

def Started (γ0 γ : GlobalState) : Prop := Frame γ0 γ ∧ γ.vars "rt_ok" = 1

def CompressInv (γ0 γ : GlobalState) : Prop :=
  Frame γ0 γ ∧ γ.vars "rt_ok" = 1 ∧
    0 ≤ γ.vars "rt_sunk" ∧ γ.vars "rt_sunk" ≤ γ0.vars "rt_source_len" ∧
    0 ≤ γ.vars "rt_polled" ∧ γ.vars "rt_polled" ≤ γ0.vars "rt_compressed_cap" ∧
    ∃ base : Nat,
      EncInv ((sourceBytes γ0).take (γ.vars "rt_sunk").toNat)
        (region γ (γ0.vars "rt_compressed") (γ.vars "rt_polled")) base (encOf γ (γ0.vars "rt_hse")) ∧
      (γ.vars "rt_sunk" < γ0.vars "rt_source_len" →
        (encOf γ (γ0.vars "rt_hse")).state = Encoder.NOT_FULL ∧ (encOf γ (γ0.vars "rt_hse")).flags = 0) ∧
      (0 < γ0.vars "rt_source_len" → γ.vars "rt_sunk" = γ0.vars "rt_source_len" →
        (encOf γ (γ0.vars "rt_hse")).state = Encoder.DONE)

def AfterCompressSink (γ0 γ : GlobalState) : Prop :=
  Frame γ0 γ ∧ γ.vars "rt_ok" = 1 ∧ γ.vars "rt_res" = Encoder.SINK_OK ∧
    0 ≤ γ.vars "rt_sunk" ∧ γ.vars "rt_sunk" < γ0.vars "rt_source_len" ∧
    0 ≤ cell γ (γ0.vars "rt_count_ptr") ∧
    γ.vars "rt_sunk" + cell γ (γ0.vars "rt_count_ptr") ≤ γ0.vars "rt_source_len" ∧
    0 ≤ γ.vars "rt_polled" ∧ γ.vars "rt_polled" ≤ γ0.vars "rt_compressed_cap" ∧
    ∃ base : Nat,
      EncInv ((sourceBytes γ0).take (γ.vars "rt_sunk" + cell γ (γ0.vars "rt_count_ptr")).toNat)
        (region γ (γ0.vars "rt_compressed") (γ.vars "rt_polled")) base (encOf γ (γ0.vars "rt_hse")) ∧
      (encOf γ (γ0.vars "rt_hse")).flags = 0 ∧
      ((encOf γ (γ0.vars "rt_hse")).state = Encoder.NOT_FULL ∨
        (encOf γ (γ0.vars "rt_hse")).state = Encoder.FILLED) ∧
      (γ.vars "rt_sunk" + cell γ (γ0.vars "rt_count_ptr") < γ0.vars "rt_source_len" →
        (encOf γ (γ0.vars "rt_hse")).state = Encoder.FILLED)

def BeforeCompressPoll (γ0 γ : GlobalState) : Prop :=
  Frame γ0 γ ∧ γ.vars "rt_ok" = 1 ∧ γ.vars "rt_res" = Encoder.POLL_MORE ∧
    0 ≤ γ.vars "rt_sunk" ∧ γ.vars "rt_sunk" ≤ γ0.vars "rt_source_len" ∧
    0 ≤ γ.vars "rt_polled" ∧ γ.vars "rt_polled" ≤ γ0.vars "rt_compressed_cap" ∧
    ∃ base : Nat,
      EncInv ((sourceBytes γ0).take (γ.vars "rt_sunk").toNat)
        (region γ (γ0.vars "rt_compressed") (γ.vars "rt_polled")) base (encOf γ (γ0.vars "rt_hse")) ∧
      (encOf γ (γ0.vars "rt_hse")).state = Encoder.FILLED ∧
      ((encOf γ (γ0.vars "rt_hse")).flags = 1 ↔ γ.vars "rt_sunk" = γ0.vars "rt_source_len")

def AfterCompressPoll (γ0 γ : GlobalState) : Prop :=
  Frame γ0 γ ∧ γ.vars "rt_ok" = 1 ∧ γ.vars "rt_res" = Encoder.POLL_EMPTY ∧
    0 ≤ γ.vars "rt_sunk" ∧ γ.vars "rt_sunk" ≤ γ0.vars "rt_source_len" ∧
    0 ≤ γ.vars "rt_polled" ∧ γ.vars "rt_polled" ≤ γ0.vars "rt_compressed_cap" ∧
    ∃ base : Nat,
      EncInv ((sourceBytes γ0).take (γ.vars "rt_sunk").toNat)
        (region γ (γ0.vars "rt_compressed") (γ.vars "rt_polled")) base (encOf γ (γ0.vars "rt_hse")) ∧
      (γ.vars "rt_sunk" < γ0.vars "rt_source_len" →
        (encOf γ (γ0.vars "rt_hse")).state = Encoder.NOT_FULL ∧ (encOf γ (γ0.vars "rt_hse")).flags = 0) ∧
      (γ.vars "rt_sunk" = γ0.vars "rt_source_len" → (encOf γ (γ0.vars "rt_hse")).state = Encoder.DONE)

def Compressed (γ0 : GlobalState) (stream : List Int) (γ : GlobalState) : Prop :=
  Frame γ0 γ ∧ γ.vars "rt_ok" = 1 ∧
    γ.vars "rt_compressed_len" = stream.length ∧
    (stream.length : Int) ≤ γ0.vars "rt_compressed_cap" ∧
    region γ (γ0.vars "rt_compressed") stream.length = stream ∧
    Format.Decodes stream (sourceBytes γ0)

def DecompressInv (γ0 : GlobalState) (stream : List Int) (γ : GlobalState) : Prop :=
  Compressed γ0 stream γ ∧
    0 ≤ γ.vars "rt_sunk" ∧ γ.vars "rt_sunk" ≤ stream.length ∧
    0 ≤ γ.vars "rt_polled" ∧ γ.vars "rt_polled" ≤ γ0.vars "rt_source_len" ∧
    DecInv (stream.take (γ.vars "rt_sunk").toNat) (region γ (γ0.vars "rt_output") (γ.vars "rt_polled"))
      (decOf γ (γ0.vars "rt_hsd")) ∧
    DecStuck (decOf γ (γ0.vars "rt_hsd"))

def AfterDecompressSink (γ0 : GlobalState) (stream : List Int) (γ : GlobalState) : Prop :=
  Compressed γ0 stream γ ∧ γ.vars "rt_res" = Decoder.SINK_OK ∧
    0 ≤ γ.vars "rt_sunk" ∧ γ.vars "rt_sunk" < stream.length ∧
    1 ≤ cell γ (γ0.vars "rt_count_ptr") ∧
    γ.vars "rt_sunk" + cell γ (γ0.vars "rt_count_ptr") ≤ stream.length ∧
    0 ≤ γ.vars "rt_polled" ∧ γ.vars "rt_polled" ≤ γ0.vars "rt_source_len" ∧
    DecInv (stream.take (γ.vars "rt_sunk" + cell γ (γ0.vars "rt_count_ptr")).toNat)
      (region γ (γ0.vars "rt_output") (γ.vars "rt_polled")) (decOf γ (γ0.vars "rt_hsd"))

def BeforeDecompressPoll (γ0 : GlobalState) (stream : List Int) (γ : GlobalState) : Prop :=
  Compressed γ0 stream γ ∧ γ.vars "rt_res" = Decoder.POLL_MORE ∧
    0 ≤ γ.vars "rt_sunk" ∧ γ.vars "rt_sunk" ≤ stream.length ∧
    0 ≤ γ.vars "rt_polled" ∧ γ.vars "rt_polled" ≤ γ0.vars "rt_source_len" ∧
    DecInv (stream.take (γ.vars "rt_sunk").toNat) (region γ (γ0.vars "rt_output") (γ.vars "rt_polled"))
      (decOf γ (γ0.vars "rt_hsd"))

def AfterDecompressPoll (γ0 : GlobalState) (stream : List Int) (γ : GlobalState) : Prop :=
  Compressed γ0 stream γ ∧ γ.vars "rt_res" = Decoder.POLL_EMPTY ∧
    0 ≤ γ.vars "rt_sunk" ∧ γ.vars "rt_sunk" ≤ stream.length ∧
    0 ≤ γ.vars "rt_polled" ∧ γ.vars "rt_polled" ≤ γ0.vars "rt_source_len" ∧
    DecInv (stream.take (γ.vars "rt_sunk").toNat) (region γ (γ0.vars "rt_output") (γ.vars "rt_polled"))
      (decOf γ (γ0.vars "rt_hsd")) ∧
    DecStuck (decOf γ (γ0.vars "rt_hsd"))

theorem fixed_setVar {γ0 γ : GlobalState} {x : GVar} {v : Int} (hx : x ∉ fixedVars)
    (h : ∀ y ∈ fixedVars, γ.vars y = γ0.vars y) :
    ∀ y ∈ fixedVars, (Globals.setVar γ x v).vars y = γ0.vars y := by
  intro y hy
  have hne : y ≠ x := fun e => hx (e ▸ hy)
  rw [setVar_vars_other hne]; exact h y hy

theorem frame_setVar {γ0 γ : GlobalState} {x : GVar} {v : Int} (hx : x ∉ fixedVars)
    (hh : ("heap_top" : GVar) ≠ x) (h : Frame γ0 γ) : Frame γ0 (Globals.setVar γ x v) :=
  ⟨h.1, fixed_setVar hx h.2.1, by rw [setVar_vars_other hh]; exact h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem frame_withMemory {γ0 γ : GlobalState} {c : List Int} (h : Frame γ0 γ)
    (hl : c.length = (memory γ).length)
    (hs : region (withMemory γ c) (γ0.vars "rt_source") (γ0.vars "rt_source_len") = sourceBytes γ0) :
    Frame γ0 (withMemory γ c) :=
  ⟨h.1, h.2.1, h.2.2.1, by rw [memory_withMemory, hl]; exact h.2.2.2.1, hs⟩

theorem fixed_facts {γ0 γ : GlobalState} (h : ∀ y ∈ fixedVars, γ.vars y = γ0.vars y) :
    γ.vars "mem_cap" = γ0.vars "mem_cap" ∧ γ.vars "rt_arena_base" = γ0.vars "rt_arena_base" ∧
    γ.vars "rt_hse" = γ0.vars "rt_hse" ∧ γ.vars "rt_hsd" = γ0.vars "rt_hsd" ∧
    γ.vars "rt_source" = γ0.vars "rt_source" ∧ γ.vars "rt_source_len" = γ0.vars "rt_source_len" ∧
    γ.vars "rt_compressed" = γ0.vars "rt_compressed" ∧
    γ.vars "rt_compressed_cap" = γ0.vars "rt_compressed_cap" ∧
    γ.vars "rt_output" = γ0.vars "rt_output" ∧ γ.vars "rt_output_cap" = γ0.vars "rt_output_cap" ∧
    γ.vars "rt_count_ptr" = γ0.vars "rt_count_ptr" :=
  ⟨h _ (by simp [fixedVars]), h _ (by simp [fixedVars]), h _ (by simp [fixedVars]),
    h _ (by simp [fixedVars]), h _ (by simp [fixedVars]), h _ (by simp [fixedVars]),
    h _ (by simp [fixedVars]), h _ (by simp [fixedVars]), h _ (by simp [fixedVars]),
    h _ (by simp [fixedVars]), h _ (by simp [fixedVars])⟩

/-- Two memories of the same length agreeing on a window read the same region there. -/
theorem region_congr {γ1 γ2 : GlobalState} {b l : Int}
    (hl : (memory γ1).length = (memory γ2).length)
    (h : ∀ a : Nat, b.toNat ≤ a → a < b.toNat + l.toNat → (memory γ1)[a]?.getD 0 = (memory γ2)[a]?.getD 0) :
    region γ1 b l = region γ2 b l := by
  unfold region
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · have same := h (b.toNat + i) (by omega) (by omega)
    by_cases inside : b.toNat + i < (memory γ1).length
    · rw [List.getElem?_eq_getElem inside,
        List.getElem?_eq_getElem (by omega : b.toNat + i < (memory γ2).length)] at same ⊢
      simpa using same
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rfl

theorem region_drop {γ : GlobalState} {b l k : Int} (hb : 0 ≤ b) (hk : 0 ≤ k) (hkl : k ≤ l) :
    region γ (b + k) (l - k) = (region γ b l).drop k.toNat := by
  unfold region
  rw [List.drop_take, List.drop_drop]
  congr 2 <;> omega

theorem region_append {γ : GlobalState} {b p q : Int} (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    region γ b (p + q) = region γ b p ++ region γ (b + p) q := by
  unfold region
  rw [show (p + q).toNat = p.toNat + q.toNat by omega, List.take_add, List.drop_drop]
  congr 3; omega

theorem region_length' {γ : GlobalState} {b l : Int} (hb : 0 ≤ b) (hl : 0 ≤ l)
    (h : b + l ≤ (memory γ).length) : (region γ b l).length = l.toNat := by
  simp only [region, List.length_take, List.length_drop]; omega

theorem pre_facts {γ0 : GlobalState} (h : roundTripPre γ0) :
    γ0.vars "mem_cap" = ((memory γ0).length : Int) ∧
    0 ≤ γ0.vars "rt_source_len" ∧ γ0.vars "rt_source_len" < 18446744073709551616 ∧
    0 ≤ γ0.vars "rt_compressed_cap" ∧ γ0.vars "rt_compressed_cap" < 18446744073709551616 ∧
    0 ≤ γ0.vars "rt_output_cap" ∧ γ0.vars "rt_output_cap" < 18446744073709551616 ∧
    γ0.vars "rt_source_len" + γ0.vars "rt_source_len" / 8 + 2 ≤ γ0.vars "rt_compressed_cap" ∧
    γ0.vars "rt_source_len" < γ0.vars "rt_output_cap" ∧
    256 ≤ γ0.vars "mem_cap" - γ0.vars "rt_arena_base" ∧
    1 ≤ γ0.vars "rt_hse" ∧ γ0.vars "rt_hse" + 1035 ≤ γ0.vars "rt_arena_base" ∧
    1 ≤ γ0.vars "rt_hsd" ∧ γ0.vars "rt_hsd" + 296 ≤ γ0.vars "rt_arena_base" ∧
    1 ≤ γ0.vars "rt_source" ∧ γ0.vars "rt_source" + γ0.vars "rt_source_len" ≤ γ0.vars "rt_arena_base" ∧
    1 ≤ γ0.vars "rt_compressed" ∧
      γ0.vars "rt_compressed" + γ0.vars "rt_compressed_cap" ≤ γ0.vars "rt_arena_base" ∧
    1 ≤ γ0.vars "rt_output" ∧ γ0.vars "rt_output" + γ0.vars "rt_output_cap" ≤ γ0.vars "rt_arena_base" ∧
    1 ≤ γ0.vars "rt_count_ptr" ∧ γ0.vars "rt_count_ptr" + 1 ≤ γ0.vars "rt_arena_base" ∧
    Disjoint (γ0.vars "rt_hse") 1035 (γ0.vars "rt_hsd") 296 ∧
    Disjoint (γ0.vars "rt_hse") 1035 (γ0.vars "rt_source") (γ0.vars "rt_source_len") ∧
    Disjoint (γ0.vars "rt_hse") 1035 (γ0.vars "rt_compressed") (γ0.vars "rt_compressed_cap") ∧
    Disjoint (γ0.vars "rt_hse") 1035 (γ0.vars "rt_output") (γ0.vars "rt_output_cap") ∧
    Disjoint (γ0.vars "rt_hse") 1035 (γ0.vars "rt_count_ptr") 1 ∧
    Disjoint (γ0.vars "rt_hsd") 296 (γ0.vars "rt_source") (γ0.vars "rt_source_len") ∧
    Disjoint (γ0.vars "rt_hsd") 296 (γ0.vars "rt_compressed") (γ0.vars "rt_compressed_cap") ∧
    Disjoint (γ0.vars "rt_hsd") 296 (γ0.vars "rt_output") (γ0.vars "rt_output_cap") ∧
    Disjoint (γ0.vars "rt_hsd") 296 (γ0.vars "rt_count_ptr") 1 ∧
    Disjoint (γ0.vars "rt_source") (γ0.vars "rt_source_len") (γ0.vars "rt_compressed")
      (γ0.vars "rt_compressed_cap") ∧
    Disjoint (γ0.vars "rt_source") (γ0.vars "rt_source_len") (γ0.vars "rt_output")
      (γ0.vars "rt_output_cap") ∧
    Disjoint (γ0.vars "rt_source") (γ0.vars "rt_source_len") (γ0.vars "rt_count_ptr") 1 ∧
    Disjoint (γ0.vars "rt_compressed") (γ0.vars "rt_compressed_cap") (γ0.vars "rt_output")
      (γ0.vars "rt_output_cap") ∧
    Disjoint (γ0.vars "rt_compressed") (γ0.vars "rt_compressed_cap") (γ0.vars "rt_count_ptr") 1 ∧
    Disjoint (γ0.vars "rt_output") (γ0.vars "rt_output_cap") (γ0.vars "rt_count_ptr") 1 := by
  obtain ⟨hcap, -, hn, hc, ho, hb, hon, har, ⟨h1, -, h1'⟩, ⟨h2, -, h2'⟩, ⟨h3, -, h3'⟩,
    ⟨h4, -, h4'⟩, ⟨h5, -, h5'⟩, ⟨h6, -, h6'⟩, hd⟩ := h
  simp only [encSize, decSize, PairwiseDisjoint, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, and_true, Int.ofNat_eq_natCast, compressBound, FitsSize,
    List.forall_mem_nil] at *
  obtain ⟨⟨d1, d2, d3, d4, d5⟩, ⟨d6, d7, d8, d9⟩, ⟨d10, d11, d12⟩, ⟨d13, d14⟩, d15, -⟩ := hd
  exact ⟨hcap, hn.1, hn.2, hc.1, hc.2, ho.1, ho.2, hb, hon, har, h1, h1', h2, h2', h3, h3', h4, h4',
    h5, h5', h6, h6', d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩

/-- A cell away from a written block and from a stored cell. -/
theorem getD_set_writeBlock {m cells : List Int} {b : Int} {c a : Nat} {v : Int}
    (fits : b.toNat + cells.length ≤ m.length) (hc : c ≠ a)
    (outside : a < b.toNat ∨ b.toNat + cells.length ≤ a) :
    ((writeBlock m b cells).set c v)[a]?.getD 0 = m[a]?.getD 0 := by
  rw [Lib.getD_set_ne hc, getD_writeBlock_outside fits outside]

theorem take_take_drop (l : List Int) (a c : Nat) : l.take a ++ (l.drop a).take c = l.take (a + c) :=
  List.take_add.symm

theorem byteString_drop {l : List Int} (h : ByteString l) (k : Nat) : ByteString (l.drop k) :=
  fun v hv => h v (List.mem_of_mem_drop hv)

theorem updGVar_glob' (σ : State) (x : GVar) (v : Int) :
    (σ.updGVar x v).glob = Globals.setVar σ.glob x v := rfl

theorem setVar_vars_eq (γ : GlobalState) (x : GVar) (v : Int) (y : GVar) :
    (Globals.setVar γ x v).vars y = if y = x then v else γ.vars y := rfl

theorem putEnc_vars (γ : GlobalState) (h : Int) (e : Enc) : (putEnc γ h e).vars = γ.vars := rfl

theorem putDec_vars (γ : GlobalState) (h : Int) (d : Dec) : (putDec γ h d).vars = γ.vars := rfl

/-- Scalars through `setVar`, `withMemory`, `putEnc`, `putDec`; memory reads through `setVar`. -/
macro "vsimp" : tactic => `(tactic| simp only [setVar_vars_eq, withMemory_vars', putEnc_vars,
  putDec_vars, GVar.mk.injEq, String.reduceEq, ite_true, ite_false, if_true, if_false,
  memory_setVar, region_setVar, cell_setVar, encOf_setVar, decOf_setVar])

macro "vsimp" " at " h:ident : tactic => `(tactic| simp only [setVar_vars_eq, withMemory_vars',
  putEnc_vars, putDec_vars, GVar.mk.injEq, String.reduceEq, ite_true, ite_false, if_true,
  if_false, memory_setVar, region_setVar, cell_setVar, encOf_setVar, decOf_setVar] at $h:ident)

/-- What a poll leaves in memory, below `bound`: the block, the counter, the bytes, and
everything else unchanged. -/
theorem poll_memory {m cells bytes contents : List Int} {b cnt buf bound : Int}
    (fits : b.toNat + cells.length ≤ m.length) (hb : 0 ≤ b) (hcnt : 0 ≤ cnt)
    (hcntl : cnt.toNat < m.length) (hbuf : 0 ≤ buf) (hbufl : buf.toNat + bytes.length ≤ m.length)
    (hbig : (bytes.length : Int) < 18446744073709551616)
    (apart1 : Disjoint b cells.length cnt 1) (apart2 : Disjoint b cells.length buf bytes.length)
    (apart3 : Disjoint cnt 1 buf bytes.length)
    (agree : AgreeBelow contents (emitBytes ((writeBlock m b cells).set cnt.toNat 0) buf cnt bytes) bound)
    (hb1 : b + cells.length ≤ bound) (hb2 : cnt + 1 ≤ bound) (hb3 : buf + bytes.length ≤ bound) :
    contents.length = m.length ∧
    (∀ a : Nat, (a : Int) < bound → a ≠ cnt.toNat → (a < buf.toNat ∨ buf.toNat + bytes.length ≤ a) →
      (a < b.toNat ∨ b.toNat + cells.length ≤ a) → contents[a]?.getD 0 = m[a]?.getD 0) ∧
    (∀ off : Nat, off < cells.length → contents[b.toNat + off]?.getD 0 = cells[off]?.getD 0) ∧
    contents[cnt.toNat]?.getD 0 = bytes.length ∧
    (contents.drop buf.toNat).take bytes.length = bytes.map (BV.norm 8) := by
  unfold Disjoint at apart1 apart2 apart3
  have wlen : (writeBlock m b cells).length = m.length := writeBlock_length fits
  have c0 : ((writeBlock m b cells).set cnt.toNat 0).getD cnt.toNat 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, Lib.getD_set_self (by rw [wlen]; exact hcntl)]
  obtain ⟨elen, ecnt, ebytes, eframe⟩ :=
    emitBytes_effect (contents := (writeBlock m b cells).set cnt.toNat 0) (bytes := bytes)
      (buf := buf) (outputSize := cnt)
      ⟨hcnt, by rw [List.length_set, wlen]; exact hcntl⟩ (by rw [c0]; omega)
      (by rw [c0, List.length_set, wlen]; omega) (by unfold Disjoint; rw [c0]; omega)
  rw [c0, Int.add_zero] at ebytes eframe
  rw [c0, Int.zero_add] at ecnt
  rw [List.length_set, wlen] at elen
  obtain ⟨alen, abelow⟩ := agree
  refine ⟨by rw [alen, elen], ?_, ?_, ?_, ?_⟩
  · intro a ha hc hbt hbl
    rw [← List.getD_eq_getElem?_getD, abelow a ha, eframe a hc hbt, List.getD_eq_getElem?_getD,
      Lib.getD_set_ne (Ne.symm hc), getD_writeBlock_outside fits hbl]
  · intro off hoff
    rw [← List.getD_eq_getElem?_getD, abelow _ (by omega), eframe _ (by omega) (by omega),
      List.getD_eq_getElem?_getD, Lib.getD_set_ne (by omega), getD_writeBlock_inside fits hoff]
  · rw [← List.getD_eq_getElem?_getD, abelow _ (by omega), ecnt]
  · rw [← ebytes]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take, List.getElem?_drop]
    split
    · have := abelow (buf.toNat + i) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this
      by_cases hin : buf.toNat + i < contents.length
      · rw [List.getElem?_eq_getElem hin, List.getElem?_eq_getElem (by omega)] at this ⊢
        simpa using this
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rfl

theorem byteString_norm {l : List Int} (h : ByteString l) : l.map (BV.norm 8) = l := by
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro v hv
  obtain ⟨h0, h1⟩ := h v hv
  rw [bvN_def, show (2 : Int) ^ 8 = 256 by rfl, Int.emod_eq_of_lt h0 h1]; rfl

set_option hygiene false in
/-- The layout facts of `roundTripPre`, under fixed names. -/
macro "layout " h:term : tactic =>
  `(tactic| obtain ⟨hcap, hn0, hn1, hc0, hc1, ho0, ho1, hbnd, hon, har, hse1, hse2, hsd1, hsd2,
    src1, src2, cmp1, cmp2, out1, out2, cnt1, cnt2, dEd, dEs, dEc, dEo, dEn, dDs, dDc, dDo, dDn,
    dSc, dSo, dSn, dCo, dCn, dOn⟩ := pre_facts $h)

theorem arenaStart (γ0 : GlobalState) :
    Step (fun γ => γ = γ0 ∧ roundTripPre γ0) (Started γ0)
      (CALL "arena_reset" [G "rt_arena_base"] ;; G "rt_ok" ::= 1) := by
  intro σ ⟨hσ, hpre⟩
  layout hpre
  refine WpD.seq_wp (WpD.call_void (vs := [γ0.vars "rt_arena_base"]) rfl (by wp_eval [hσ]) rfl rfl
    ?_ ?_)
  · show ArenaReset.spec.pre _ σ.glob
    simp only [ArenaReset.spec, hσ]; omega
  · intro γ' hγ'
    simp only [ArenaReset.spec, hσ] at hγ'
    refine WpD.gassign (v := 1) (by wp_eval) ?_
    show Started γ0 (Globals.setVar γ' "rt_ok" 1)
    subst hγ'
    refine ⟨⟨hpre, ?_, ?_, rfl, rfl⟩, setVar_vars_same _ _ _⟩
    · exact fixed_setVar (by decide) (fixed_setVar (by decide) (fun _ _ => rfl))
    · rw [setVar_vars_other (by decide), setVar_vars_same]

theorem compressStart (γ0 : GlobalState) :
    Step (Started γ0) (CompressInv γ0)
      (CALL "heatshrink_encoder_reset" [G "rt_hse"] ;; G "rt_sunk" ::= BV.lit 64 0 ;;
        G "rt_polled" ::= BV.lit 64 0) := by
  intro σ ⟨hfr, hok⟩
  have hfr' := hfr
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr'
  layout hpre
  obtain ⟨-, -, hhse, -, -, -, -, -, -, -, -⟩ := fixed_facts hfix
  have blk : EncoderBlock σ.glob (γ0.vars "rt_hse") :=
    ⟨by omega, by omega, by rw [encSize]; omega, by rw [encSize, hlen]; omega⟩
  obtain ⟨hidx, -, -⟩ := encOf_lengths blk
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = EncoderModel.reset (encOf σ.glob (γ0.vars "rt_hse")) := ⟨_, rfl⟩
  have hidx1 : e1.index.length = 512 := by rw [he1]; exact hidx
  have hbuf1 : e1.buffer.length = 512 := by rw [he1]; exact List.length_replicate ..
  have hcells : e1.cells.length = 1035 := by rw [enc_cells_length, hidx1, hbuf1]
  refine WpD.seq_wp (WpD.call_void (vs := [γ0.vars "rt_hse"]) rfl (by wp_eval [hhse]) rfl rfl
    ?_ ?_)
  · show EncoderReset.spec.pre _ σ.glob
    exact blk
  · intro γ' hγ'
    simp only [EncoderReset.spec] at hγ'
    rw [← he1] at hγ'
    refine WpD.gassign_seq (v := 0) (by wp_eval) ?_
    refine WpD.gassign (v := 0) (by wp_eval) ?_
    show CompressInv γ0 (Globals.setVar (Globals.setVar γ' "rt_sunk" 0) "rt_polled" 0)
    subst hγ'
    have henc : encOf (putEnc σ.glob (γ0.vars "rt_hse") e1) (γ0.vars "rt_hse") = e1 :=
      encOf_putEnc blk hidx1 hbuf1
    have hfits : (γ0.vars "rt_hse").toNat + e1.cells.length ≤ (memory σ.glob).length := by
      rw [hcells, hlen]; omega
    refine ⟨frame_setVar (by decide) (by decide) (frame_setVar (by decide) (by decide)
      (frame_withMemory hfr ?_ ?_)), ?_, ?_, ?_, ?_, ?_, 0, ?_, ?_, ?_⟩
    · rw [putEncMem, writeBlock_length hfits]
    · show region (withMemory σ.glob (writeBlock (memory σ.glob) _ e1.cells)) _ _ = _
      rw [region_writeBlock_apart (by omega) (by omega) (by omega) hfits
        (by rw [hcells]; exact dEs),
        hsrc]
    · rw [setVar_vars_other (by decide), setVar_vars_other (by decide)]; exact hok
    · rw [setVar_vars_other (by decide), setVar_vars_same]; omega
    · rw [setVar_vars_other (by decide), setVar_vars_same]; omega
    · rw [setVar_vars_same]; omega
    · rw [setVar_vars_same]; omega
    · rw [setVar_vars_same, setVar_vars_other (by decide), setVar_vars_same, region_setVar,
        region_setVar, encOf_setVar, encOf_setVar, henc]
      simp only [region, Int.toNat_zero, List.take_zero]
      rw [he1]; exact encInv_reset hidx
    · intro _
      rw [encOf_setVar, encOf_setVar, henc, he1]
      exact ⟨rfl, rfl⟩
    · intro hpos hz
      rw [setVar_vars_other (by decide), setVar_vars_same] at hz
      omega

theorem compressSink (γ0 : GlobalState) :
    Step (fun γ => CompressInv γ0 γ ∧ γ.vars "rt_sunk" < γ0.vars "rt_source_len")
      (AfterCompressSink γ0) cSink := by
  intro σ ⟨⟨hfr, hok, hs0, hs1, hp0, hp1, base, hinv, hnf, hdone⟩, hlt⟩
  have hfr' := hfr
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr'
  layout hpre
  have hbytes : ByteString (sourceBytes γ0) := hpre.2.1
  obtain ⟨-, -, hhse, -, hsrcv, hnv, -, -, -, -, hcntv⟩ := fixed_facts hfix
  generalize hsunk : σ.glob.vars "rt_sunk" = sunk at *
  have blk : EncoderBlock σ.glob (γ0.vars "rt_hse") :=
    ⟨by omega, by omega, by rw [encSize]; omega, by rw [encSize, hlen]; omega⟩
  have hsub : (γ0.vars "rt_source_len" - sunk) % 18446744073709551616 =
      γ0.vars "rt_source_len" - sunk := Int.emod_eq_of_lt (by omega) (by omega)
  unfold cSink
  refine WpD.seq_wp (WpD.lcall_returning
    (vs := [γ0.vars "rt_hse", γ0.vars "rt_source" + sunk, γ0.vars "rt_source_len" - sunk,
      γ0.vars "rt_count_ptr"]) rfl (by wp_eval [hhse, hsrcv, hnv, hcntv, hsunk, hsub]) rfl rfl
    ?_ ?_)
  · show EncoderSink.spec.pre _ σ.glob
    unfold Disjoint at dEs dEn dSn
    refine ⟨⟨blk, hinv.1⟩, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, and_true, encSize, List.forall_mem_nil, false_implies,
      implies_true]
    omega
  · intro v γ' hpost
    simp only [EncoderSink.spec] at hpost
    obtain ⟨hv, hγ'⟩ := hpost
    have hsrc' : region σ.glob (γ0.vars "rt_source" + sunk) (γ0.vars "rt_source_len" - sunk) =
        (sourceBytes γ0).drop sunk.toNat := by
      rw [region_drop (by omega) hs0 (by omega), hsrc]
    have hslen : ((region σ.glob (γ0.vars "rt_source" + sunk) (γ0.vars "rt_source_len" - sunk)).length : Int)
        = γ0.vars "rt_source_len" - sunk := by
      rw [region_length' (by omega) (by omega) (by rw [hlen]; omega)]; omega
    obtain ⟨hr1, count, hc, hc0, hc1, hinv', hfl, hst, hfill⟩ :=
      encInv_sink hinv (hnf hlt).1 (hnf hlt).2 (by rw [hsrc']; exact byteString_drop hbytes _) hslen
        (by omega) ⟨by omega, by omega⟩
    generalize hstep : EncoderModel.sink (encOf σ.glob (γ0.vars "rt_hse"))
      (region σ.glob (γ0.vars "rt_source" + sunk) (γ0.vars "rt_source_len" - sunk))
      (γ0.vars "rt_source_len" - sunk) = step at hr1 hc hinv' hfl hst hfill hv hγ'
    rw [hc] at hγ'
    simp only at hγ'
    rw [hsrc', take_take_drop] at hinv'
    have hidx := hinv'.1.1
    have hbuf := hinv'.1.2.1
    have hcells : step.2.1.cells.length = 1035 := by rw [enc_cells_length, hidx, hbuf]
    have hfits : (γ0.vars "rt_hse").toNat + step.2.1.cells.length ≤ (memory σ.glob).length := by
      rw [hcells, hlen]; omega
    have hcnt : (γ0.vars "rt_count_ptr").toNat < (putEncMem (memory σ.glob) (γ0.vars "rt_hse") step.2.1).length := by
      rw [putEncMem, writeBlock_length hfits, hlen]; omega
    refine WpD.gassign (v := v) (by wp_eval) ?_
    show AfterCompressSink γ0 (Globals.setVar γ' "rt_res" v)
    subst hγ'
    unfold Disjoint at dEs dEn dSn dEc dCn
    have hmem : ∀ a : Nat, a ≠ (γ0.vars "rt_count_ptr").toNat →
        (a < (γ0.vars "rt_hse").toNat ∨ (γ0.vars "rt_hse").toNat + 1035 ≤ a) →
        (memory (Globals.setVar (withMemory σ.glob ((putEncMem (memory σ.glob) (γ0.vars "rt_hse")
          step.2.1).set (γ0.vars "rt_count_ptr").toNat count)) "rt_res" v))[a]?.getD 0 =
          (memory σ.glob)[a]?.getD 0 := by
      intro a ha hb
      rw [memory_setVar, memory_withMemory, putEncMem]
      exact getD_set_writeBlock hfits (Ne.symm ha) (by rw [hcells]; exact hb)
    have hlen' : (memory (Globals.setVar (withMemory σ.glob ((putEncMem (memory σ.glob) (γ0.vars "rt_hse")
          step.2.1).set (γ0.vars "rt_count_ptr").toNat count)) "rt_res" v)).length = (memory σ.glob).length := by
      rw [memory_setVar, memory_withMemory, List.length_set, putEncMem, writeBlock_length hfits]
    have hcell : cell (Globals.setVar (withMemory σ.glob ((putEncMem (memory σ.glob) (γ0.vars "rt_hse")
          step.2.1).set (γ0.vars "rt_count_ptr").toNat count)) "rt_res" v) (γ0.vars "rt_count_ptr") = count := by
      rw [cell, memory_setVar, memory_withMemory, List.getD_eq_getElem?_getD, Lib.getD_set_self hcnt]
    have henc : encOf (Globals.setVar (withMemory σ.glob ((putEncMem (memory σ.glob) (γ0.vars "rt_hse")
          step.2.1).set (γ0.vars "rt_count_ptr").toNat count)) "rt_res" v) (γ0.vars "rt_hse") = step.2.1 := by
      have h1 : encOf (Globals.setVar (withMemory σ.glob ((putEncMem (memory σ.glob) (γ0.vars "rt_hse")
          step.2.1).set (γ0.vars "rt_count_ptr").toNat count)) "rt_res" v) (γ0.vars "rt_hse") =
          encOf (putEnc σ.glob (γ0.vars "rt_hse") step.2.1) (γ0.vars "rt_hse") := by
        unfold encOf
        congr 1
        refine region_congr (by rw [hlen', putEnc, memory_withMemory, putEncMem, writeBlock_length hfits]) ?_
        intro a ha1 ha2
        rw [encSize] at ha2
        rw [memory_setVar, memory_withMemory, putEnc, memory_withMemory, Lib.getD_set_ne (by omega)]
      rw [h1, encOf_putEnc blk hidx hbuf]
    unfold AfterCompressSink
    vsimp
    vsimp at hcell
    vsimp at henc
    vsimp at hmem
    vsimp at hlen'
    rw [hcell, henc]
    refine ⟨frame_setVar (by decide) (by decide) ⟨hpre, hfix, hheap, by rw [hlen', hlen], ?_⟩,
      hok, by rw [hv, hr1], by omega, by omega, hc0, by omega, hp0, hp1, base, ?_, hfl, hst,
      fun h => hfill (by omega)⟩
    · rw [← hsrc]
      refine region_congr hlen' ?_
      intro a ha1 ha2
      exact hmem a (by omega) (by omega)
    · rw [hsunk, show (sunk + count).toNat = sunk.toNat + count.toNat by omega]
      have hreg : region (withMemory σ.glob ((putEncMem (memory σ.glob) (γ0.vars "rt_hse")
          step.2.1).set (γ0.vars "rt_count_ptr").toNat count)) (γ0.vars "rt_compressed")
          (σ.glob.vars "rt_polled") = region σ.glob (γ0.vars "rt_compressed") (σ.glob.vars "rt_polled") := by
        refine region_congr hlen' ?_
        intro a ha1 ha2
        exact hmem a (by omega) (by omega)
      rw [hreg]; exact hinv'

theorem compressCount (γ0 : GlobalState) :
    Step (AfterCompressSink γ0) (BeforeCompressPoll γ0) (cCount ;; cFinish1 ;; G "rt_res" ::= 1) := by
  intro σ ⟨hfr, hok, hres, hs0, hslt, ht0, hst, hp0, hp1, base, hinv, hfl, hstate, hfill⟩
  have hfr' := hfr
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr'
  layout hpre
  obtain ⟨-, -, hhse, -, hsrcv, hnv, -, -, -, -, hcntv⟩ := fixed_facts hfix
  generalize hsunk : σ.glob.vars "rt_sunk" = sunk at *
  generalize htk : cell σ.glob (γ0.vars "rt_count_ptr") = taken at *
  have hrd : (σ.glob.arrs "mem")[(γ0.vars "rt_count_ptr").toNat]?.getD 0 = taken := by
    rw [← htk, cell, List.getD_eq_getElem?_getD]; rfl
  have hm1 : (sunk + taken) % 18446744073709551616 = sunk + taken :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hm2 : γ0.vars "rt_source_len" % 18446744073709551616 = γ0.vars "rt_source_len" :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hml : (γ0.vars "rt_count_ptr").toNat < (σ.glob.arrs "mem").length := by
    show _ < (memory σ.glob).length
    rw [hlen]; omega
  unfold cCount cFinish1
  refine WpD.gassign_seq (v := sunk + taken) (by wp_eval_omega [hsunk, hcntv, hrd, hm1]) ?_
  have blk : EncoderBlock σ.glob (γ0.vars "rt_hse") :=
    ⟨by omega, by omega, by rw [encSize]; omega, by rw [encSize, hlen]; omega⟩
  by_cases hall : sunk + taken = γ0.vars "rt_source_len"
  · refine WpD.ite_true_seq (by wp_eval [hnv, hm1, hm2, hall]) ?_
    refine WpD.seq_assoc ?_
    refine WpD.seq_wp (WpD.lcall_returning (vs := [γ0.vars "rt_hse"]) rfl (by wp_eval [hhse]) rfl rfl
      ?_ ?_)
    · show EncoderFinish.spec.pre _ _
      exact blk
    · intro v γ' hpost
      simp only [EncoderFinish.spec] at hpost
      obtain ⟨hv, hγ'⟩ := hpost
      refine WpD.gassign_seq (v := v) (by wp_eval) ?_
      refine WpD.gassign (v := 1) (by wp_eval) ?_
      show BeforeCompressPoll γ0 (Globals.setVar (Globals.setVar γ' "rt_res" v) "rt_res" 1)
      rw [updGVar_glob', encOf_setVar] at hγ'
      have hns : (encOf σ.glob (γ0.vars "rt_hse")).state ≠ Encoder.SAVE_BACKLOG := by
        rcases hstate with h | h <;> rw [h] <;> decide
      obtain ⟨hinv', hfl', -, hst'⟩ := encInv_finish hinv hns
      generalize hfe : EncoderModel.finish (encOf σ.glob (γ0.vars "rt_hse")) = fe at hinv' hfl' hst' hγ'
      have hidx := hinv'.1.1
      have hbuf := hinv'.1.2.1
      have hcells : fe.2.cells.length = 1035 := by rw [enc_cells_length, hidx, hbuf]
      have hfits : (γ0.vars "rt_hse").toNat + fe.2.cells.length ≤ (memory σ.glob).length := by
        rw [hcells, hlen]; omega
      have blk1 : EncoderBlock (Globals.setVar σ.glob "rt_sunk" (sunk + taken)) (γ0.vars "rt_hse") := blk
      subst hγ'
      unfold BeforeCompressPoll
      vsimp
      rw [encOf_putEnc blk1 hidx hbuf]
      unfold Disjoint at dEs dEc
      have hregc : region (putEnc (Globals.setVar σ.glob "rt_sunk" (sunk + taken)) (γ0.vars "rt_hse") fe.2)
          (γ0.vars "rt_compressed") (σ.glob.vars "rt_polled") =
          region σ.glob (γ0.vars "rt_compressed") (σ.glob.vars "rt_polled") :=
        region_writeBlock_apart (by omega) (by omega) hp0 hfits (by unfold Disjoint; rw [hcells]; omega)
      have hregs : region (putEnc (Globals.setVar σ.glob "rt_sunk" (sunk + taken)) (γ0.vars "rt_hse") fe.2)
          (γ0.vars "rt_source") (γ0.vars "rt_source_len") = sourceBytes γ0 := by
        rw [← hsrc]
        exact region_writeBlock_apart (by omega) (by omega) hn0 hfits (by unfold Disjoint; rw [hcells]; omega)
      rw [hregc]
      refine ⟨frame_setVar (by decide) (by decide) (frame_setVar (by decide) (by decide)
        (frame_withMemory (frame_setVar (by decide) (by decide) hfr) ?_ hregs)),
        hok, rfl, by omega, by omega, hp0, hp1, base, ?_, ?_, ?_⟩
      · rw [memory_setVar, putEncMem, writeBlock_length hfits]
      · rw [hall]; simpa [hall] using hinv'
      · rw [hst']; rcases hstate with h | h <;> simp [h, Encoder.NOT_FULL, Encoder.FILLED]
      · rw [hfl']; simp [hall]
  · refine WpD.ite_false_seq (by wp_eval [hnv, hm1, hm2]; omega) ?_
    refine WpD.skip_seq ?_
    refine WpD.gassign (v := 1) (by wp_eval) ?_
    show BeforeCompressPoll γ0 (Globals.setVar (Globals.setVar σ.glob "rt_sunk" (sunk + taken)) "rt_res" 1)
    unfold BeforeCompressPoll
    vsimp
    refine ⟨frame_setVar (by decide) (by decide) (frame_setVar (by decide) (by decide) hfr),
      hok, rfl, by omega, by omega, hp0, hp1, base, ?_, hfill (by omega), ?_⟩
    · rw [show (sunk + taken).toNat = (sunk + taken).toNat from rfl]; exact hinv
    · rw [hfl]; constructor <;> intro h <;> omega

theorem compressPollOnce (γ0 : GlobalState) :
    Step (BeforeCompressPoll γ0) (AfterCompressPoll γ0) cPollBody := by
  intro σ ⟨hfr, hok, hres, hs0, hs1, hp0, hp1, base, hinv, hfilled, hflag⟩
  have hfr' := hfr
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr'
  layout hpre
  obtain ⟨hcapv, -, hhse, -, hsrcv, hnv, hcompv, hcapcv, -, -, hcntv⟩ := fixed_facts hfix
  generalize hpol : σ.glob.vars "rt_polled" = polled at *
  generalize hsk : σ.glob.vars "rt_sunk" = sunk at *
  have blk : EncoderBlock σ.glob (γ0.vars "rt_hse") :=
    ⟨by omega, by omega, by rw [encSize]; omega, by rw [encSize, hlen]; omega⟩
  have hout : (region σ.glob (γ0.vars "rt_compressed") polled).length = polled.toNat :=
    region_length' (by omega) hp0 (by rw [hlen]; omega)
  have hinl : ((sourceBytes γ0).take sunk.toNat).length ≤ sunk.toNat := List.length_take_le _ _
  have hbnd0 := encInv_bound hinv
  rw [hout] at hbnd0
  have hpc : polled < γ0.vars "rt_compressed_cap" := by omega
  have hsub : (γ0.vars "rt_compressed_cap" - polled) % 18446744073709551616 =
      γ0.vars "rt_compressed_cap" - polled := Int.emod_eq_of_lt (by omega) (by omega)
  unfold cPollBody
  refine WpD.seq_assoc ?_
  refine WpD.seq_wp (WpD.lcall_returning
    (vs := [γ0.vars "rt_hse", γ0.vars "rt_compressed" + polled, γ0.vars "rt_compressed_cap" - polled,
      γ0.vars "rt_count_ptr"]) rfl (by wp_eval [hhse, hcompv, hcapcv, hcntv, hpol, hsub]) rfl rfl
    ?_ ?_)
  · show EncoderPoll.spec.pre _ σ.glob
    unfold Disjoint at dEc dEn dCn
    refine ⟨⟨blk, hinv.1⟩, by omega, by omega, by omega,
      ⟨⟨by omega, by omega, by rw [hlen]; omega⟩, ⟨by omega, by omega, by rw [hlen]; omega⟩,
        ⟨by omega, by omega⟩, ?_⟩, ⟨⟨by rw [hcapv, hcap, hlen]; rfl, by omega, by omega⟩, by rw [encSize]; omega⟩,
      by omega, by omega⟩
    simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, and_true, encSize, List.forall_mem_nil, false_implies,
      implies_true]
    omega
  · intro v γ' hpost
    simp only [EncoderPoll.spec] at hpost
    obtain ⟨e, bytes, contents, hrun, hγ', hagree⟩ := hpost
    obtain ⟨hr, base', hinv', hstate', hfl'⟩ :=
      encInv_run hrun (out := region σ.glob (γ0.vars "rt_compressed") polled) (by simpa using hinv)
        (by simp; omega) (by omega) (by rw [hout]; omega)
    have hidx := hinv'.1.1
    have hbuf := hinv'.1.2.1
    have hcells : e.cells.length = 1035 := by rw [enc_cells_length, hidx, hbuf]
    have hbnd1 := encInv_bound hinv'
    simp only [List.length_append, hout] at hbnd1
    have hbig : polled + bytes.length < γ0.vars "rt_compressed_cap" := by omega
    have hbytes : ByteString bytes := fun x hx => hinv'.2.2.1 x (List.mem_append_right _ hx)
    rw [hheap, putEncMem] at hagree
    unfold Disjoint at dEc dEn dCn dEs dSc dSn
    obtain ⟨clen, cother, cblock, ccnt, cbytes⟩ :=
      poll_memory (m := memory σ.glob) (cells := e.cells) (bytes := bytes) (contents := contents)
        (b := γ0.vars "rt_hse") (cnt := γ0.vars "rt_count_ptr") (buf := γ0.vars "rt_compressed" + polled)
        (bound := γ0.vars "rt_arena_base") (by rw [hcells, hlen]; omega) (by omega) (by omega)
        (by rw [hlen]; omega) (by omega) (by rw [hlen]; omega) (by omega)
        (by unfold Disjoint; rw [hcells]; omega) (by unfold Disjoint; rw [hcells]; omega)
        (by unfold Disjoint; omega) hagree (by rw [hcells]; omega) (by omega) (by omega)
    subst hγ'
    have harr : (withMemory σ.glob contents).arrs "mem" = contents := memory_withMemory _ _
    have hm : (polled + (bytes.length : Int)) % 18446744073709551616 = polled + bytes.length :=
      Int.emod_eq_of_lt (by omega) (by omega)
    refine WpD.gassign_seq (v := v) (by wp_eval) ?_
    refine WpD.gassign (v := polled + bytes.length)
      (by wp_eval_omega [withMemory_vars', harr, hpol, hcntv, ccnt, hm, clen, hlen]) ?_
    show AfterCompressPoll γ0 (Globals.setVar (Globals.setVar (withMemory σ.glob contents) "rt_res" v)
      "rt_polled" (polled + bytes.length))
    have hregs : region (withMemory σ.glob contents) (γ0.vars "rt_source") (γ0.vars "rt_source_len") =
        sourceBytes γ0 := by
      rw [← hsrc]
      refine region_congr (by rw [memory_withMemory, clen]) ?_
      intro a ha1 ha2
      rw [memory_withMemory]
      exact cother a (by omega) (by omega) (by omega) (by rw [hcells]; omega)
    have henc : encOf (withMemory σ.glob contents) (γ0.vars "rt_hse") = e := by
      have h1 : encOf (withMemory σ.glob contents) (γ0.vars "rt_hse") =
          encOf (putEnc σ.glob (γ0.vars "rt_hse") e) (γ0.vars "rt_hse") := by
        unfold encOf
        congr 1
        refine region_congr (by rw [memory_withMemory, clen, putEnc, memory_withMemory, putEncMem,
          writeBlock_length (by rw [hcells, hlen]; omega)]) ?_
        intro a ha1 ha2
        rw [encSize] at ha2
        rw [memory_withMemory, putEnc, memory_withMemory, putEncMem,
          show a = (γ0.vars "rt_hse").toNat + (a - (γ0.vars "rt_hse").toNat) by omega,
          cblock _ (by rw [hcells]; omega),
          getD_writeBlock_inside (by rw [hcells, hlen]; omega) (by rw [hcells]; omega)]
      rw [h1, encOf_putEnc blk hidx hbuf]
    have hregc : region (withMemory σ.glob contents) (γ0.vars "rt_compressed") (polled + bytes.length) =
        region σ.glob (γ0.vars "rt_compressed") polled ++ bytes := by
      rw [region_append (by omega) hp0 (by omega)]
      congr 1
      · refine region_congr (by rw [memory_withMemory, clen]) ?_
        intro a ha1 ha2
        rw [memory_withMemory]
        exact cother a (by omega) (by omega) (by omega) (by rw [hcells]; omega)
      · unfold region
        rw [memory_withMemory, Int.toNat_natCast, cbytes, byteString_norm hbytes]
    unfold AfterCompressPoll
    vsimp
    simp only [hsk]
    rw [henc, hregc]
    have hflags := hinv'.2.2.2.2.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hwf0, -⟩ := hinv.1
    refine ⟨frame_setVar (by decide) (by decide) (frame_setVar (by decide) (by decide)
      (frame_withMemory hfr (by rw [clen]) hregs)), hok, hr, hs0, hs1, by omega, by omega, base',
      hinv', ?_, ?_⟩
    · intro hlt
      have h0 : (encOf σ.glob (γ0.vars "rt_hse")).flags = 0 := by
        rcases hwf0 with h | h
        · exact h
        · exact absurd (hflag.mp h) (by omega)
      have he0 : e.flags = 0 := by rw [hfl', h0]
      refine ⟨?_, he0⟩
      rcases hstate' with h | h
      · exact h
      · have := (hflags.2 (Or.inr h)).1; omega
    · intro heq
      have he1 : e.flags = 1 := by rw [hfl']; exact hflag.mpr heq
      rcases hstate' with h | h
      · exact absurd h (hflags.1 he1).1
      · exact h

theorem compressPollLoop (γ0 : GlobalState) :
    Step (BeforeCompressPoll γ0) (AfterCompressPoll γ0) cPollLoop := by
  refine Step.pre (fun γ h => Or.inl h)
    (Step.loop (I := fun γ => BeforeCompressPoll γ0 γ ∨ AfterCompressPoll γ0 γ)
      (B := BeforeCompressPoll γ0) ?_ (Step.post (compressPollOnce γ0) (fun γ h => Or.inr h)))
  intro σ h
  rcases h with h | h
  · refine ⟨true, ?_, fun _ => h, fun h' => absurd h' (by decide)⟩
    have := h.2.2.1
    wp_eval [this]; rfl
  · refine ⟨false, ?_, fun h' => absurd h' (by decide), fun _ => h⟩
    have := h.2.2.1
    wp_eval [this]; decide

theorem compressClose (γ0 : GlobalState) :
    Step (AfterCompressPoll γ0) (CompressInv γ0) cClose := by
  intro σ ⟨hfr, hok, hres, hs0, hs1, hp0, hp1, base, hinv, hnf, hdone⟩
  have hfr' := hfr
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr'
  layout hpre
  obtain ⟨-, -, hhse, -, -, hnv, -, -, -, -, -⟩ := fixed_facts hfix
  generalize hsk : σ.glob.vars "rt_sunk" = sunk at *
  have hm1 : sunk % 18446744073709551616 = sunk := Int.emod_eq_of_lt (by omega) (by omega)
  have hm2 : γ0.vars "rt_source_len" % 18446744073709551616 = γ0.vars "rt_source_len" :=
    Int.emod_eq_of_lt (by omega) (by omega)
  unfold cClose
  refine WpD.ite_false_seq (by wp_eval [hres]; decide) (WpD.skip_seq ?_)
  by_cases hall : sunk = γ0.vars "rt_source_len"
  · refine WpD.ite_true (by wp_eval [hsk, hnv, hm1, hm2, hall]) ?_
    have blk : EncoderBlock σ.glob (γ0.vars "rt_hse") :=
      ⟨by omega, by omega, by rw [encSize]; omega, by rw [encSize, hlen]; omega⟩
    have hdn := hdone hall
    refine WpD.seq_assoc ?_
    refine WpD.seq_wp (WpD.lcall_returning (vs := [γ0.vars "rt_hse"]) rfl (by wp_eval [hhse]) rfl rfl
      ?_ ?_)
    · show EncoderFinish.spec.pre _ _
      exact blk
    · intro v γ' hpost
      simp only [EncoderFinish.spec] at hpost
      obtain ⟨hv, hγ'⟩ := hpost
      have hns : (encOf σ.glob (γ0.vars "rt_hse")).state ≠ Encoder.SAVE_BACKLOG := by
        rw [hdn]; decide
      obtain ⟨hinv', hfl', hdoneiff, hst'⟩ := encInv_finish hinv hns
      have hv0 : v = 0 := by rw [hv]; exact hdoneiff.mpr hdn
      refine WpD.gassign_seq (v := v) (by wp_eval) ?_
      refine WpD.ite_false (by wp_eval [hv0]) (WpD.skip ?_)
      show CompressInv γ0 (Globals.setVar γ' "rt_res" v)
      generalize hfe : EncoderModel.finish (encOf σ.glob (γ0.vars "rt_hse")) = fe at hinv' hfl' hst' hγ'
      have hidx := hinv'.1.1
      have hbuf := hinv'.1.2.1
      have hcells : fe.2.cells.length = 1035 := by rw [enc_cells_length, hidx, hbuf]
      have hfits : (γ0.vars "rt_hse").toNat + fe.2.cells.length ≤ (memory σ.glob).length := by
        rw [hcells, hlen]; omega
      subst hγ'
      unfold CompressInv
      vsimp
      simp only [hsk]
      rw [encOf_putEnc blk hidx hbuf]
      unfold Disjoint at dEs dEc
      have hregc : region (putEnc σ.glob (γ0.vars "rt_hse") fe.2)
          (γ0.vars "rt_compressed") (σ.glob.vars "rt_polled") =
          region σ.glob (γ0.vars "rt_compressed") (σ.glob.vars "rt_polled") :=
        region_writeBlock_apart (by omega) (by omega) hp0 hfits (by unfold Disjoint; rw [hcells]; omega)
      have hregs : region (putEnc σ.glob (γ0.vars "rt_hse") fe.2)
          (γ0.vars "rt_source") (γ0.vars "rt_source_len") = sourceBytes γ0 := by
        rw [← hsrc]
        exact region_writeBlock_apart (by omega) (by omega) hn0 hfits (by unfold Disjoint; rw [hcells]; omega)
      rw [hregc]
      refine ⟨frame_setVar (by decide) (by decide) (frame_withMemory hfr ?_ hregs),
        hok, hs0, hs1, hp0, hp1, base, hinv', fun h => absurd hall (by omega), fun _ _ => ?_⟩
      · rw [putEncMem, writeBlock_length hfits]
      · rw [hst', hdn]; decide
  · refine WpD.ite_false (by wp_eval [hsk, hnv, hm1, hm2]; omega) (WpD.skip ?_)
    exact ⟨hfr, hok, by omega, by omega, hp0, hp1, base, by rw [hsk]; exact hinv,
      fun h => hnf (by omega), fun _ h => absurd h (by omega)⟩

theorem compressBody (γ0 : GlobalState) :
    Step (fun γ => CompressInv γ0 γ ∧ γ.vars "rt_sunk" < γ0.vars "rt_source_len") (CompressInv γ0)
      cBody := by
  refine Step.seq (compressSink γ0) (Step.ite (P1 := fun _ => False) (P2 := AfterCompressSink γ0) ?_
    Step.none (Step.snoc3 (compressCount γ0) (Step.seq (compressPollLoop γ0) (compressClose γ0))))
  intro σ h
  have := h.2.2.1
  exact ⟨false, by wp_eval [this]; decide, fun h' => absurd h' (by decide), fun _ => h⟩

theorem compressLoop (γ0 : GlobalState) :
    Step (CompressInv γ0) (fun γ => CompressInv γ0 γ ∧ γ.vars "rt_sunk" = γ0.vars "rt_source_len")
      cLoop := by
  refine Step.loop ?_ (compressBody γ0)
  intro σ h
  obtain ⟨hfr, hok, hs0, hs1, -⟩ := id h
  have hfr' := hfr
  obtain ⟨hpre, hfix, -, -, -⟩ := hfr'
  layout hpre
  obtain ⟨-, -, -, -, -, hnv, -, -, -, -, -⟩ := fixed_facts hfix
  have hm1 : σ.glob.vars "rt_sunk" % 18446744073709551616 = σ.glob.vars "rt_sunk" :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hm2 : γ0.vars "rt_source_len" % 18446744073709551616 = γ0.vars "rt_source_len" :=
    Int.emod_eq_of_lt (by omega) (by omega)
  by_cases hlt : σ.glob.vars "rt_sunk" < γ0.vars "rt_source_len"
  · exact ⟨true, by unfold cGuard; wp_eval [hnv, hm1, hm2, hok, hlt], fun _ => ⟨h, hlt⟩,
      fun h' => absurd h' (by decide)⟩
  · exact ⟨false, by unfold cGuard; wp_eval [hnv, hm1, hm2, hok, hlt], fun h' => absurd h' (by decide),
      fun _ => ⟨h, by omega⟩⟩

theorem compressDone (γ0 : GlobalState) :
    Step (fun γ => CompressInv γ0 γ ∧ γ.vars "rt_sunk" = γ0.vars "rt_source_len")
      (fun γ => ∃ stream, Compressed γ0 stream γ) (G "rt_compressed_len" ::= G "rt_polled") := by
  refine Step.gassign ?_
  rintro σ ⟨⟨hfr, hok, hs0, hs1, hp0, hp1, base, hinv, -, hdone⟩, heq⟩
  have hfr' := hfr
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr'
  layout hpre
  refine ⟨σ.glob.vars "rt_polled", by wp_eval, ?_⟩
  have hsl : (sourceBytes γ0).length ≤ (γ0.vars "rt_source_len").toNat := by
    simp only [sourceBytes, region, List.length_take]; omega
  rw [heq, List.take_of_length_le hsl] at hinv
  generalize hout : region σ.glob (γ0.vars "rt_compressed") (σ.glob.vars "rt_polled") = out at hinv
  have holen : out.length = (σ.glob.vars "rt_polled").toNat := by
    rw [← hout]; exact region_length' (by omega) hp0 (by rw [hlen]; omega)
  have hdec : Format.Decodes out (sourceBytes γ0) := by
    rcases Int.lt_or_eq_of_le hn0 with hpos | hz
    · exact encInv_decodes hinv (hdone hpos heq)
    · have hb := encInv_bound hinv
      have hns : sourceBytes γ0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hns] at hb ⊢
      have hno : out = [] := List.eq_nil_of_length_eq_zero (by simp at hb; omega)
      rw [hno]; decide
  refine ⟨out, frame_setVar (by decide) (by decide) hfr, ?_, ?_, ?_, ?_, hdec⟩
  · vsimp; exact hok
  · vsimp; omega
  · omega
  · vsimp; rw [holen, Int.toNat_of_nonneg hp0, hout]

theorem compressPhase (γ0 : GlobalState) :
    Step (Started γ0) (fun γ => ∃ stream, Compressed γ0 stream γ) cPhase :=
  Step.snoc3 (compressStart γ0) (Step.seq (compressLoop γ0) (compressDone γ0))

theorem compressed_setVar {γ0 γ : GlobalState} {s : List Int} {x : GVar} {v : Int}
    (hx : x ∉ fixedVars) (hh : ("heap_top" : GVar) ≠ x) (hk : ("rt_ok" : GVar) ≠ x)
    (hl : ("rt_compressed_len" : GVar) ≠ x) (h : Compressed γ0 s γ) :
    Compressed γ0 s (Globals.setVar γ x v) := by
  obtain ⟨hfr, hok, hcl, hle, hreg, hdec⟩ := h
  exact ⟨frame_setVar hx hh hfr, by rw [setVar_vars_other hk]; exact hok,
    by rw [setVar_vars_other hl]; exact hcl, hle, hreg, hdec⟩

/-- A memory that differs from `γ`'s only in the decoder block, the counter and the output
buffer keeps the compressed stream and the source. -/
theorem compressed_withMemory {γ0 γ : GlobalState} {s c : List Int} (h : Compressed γ0 s γ)
    (hl : c.length = (memory γ).length)
    (hag : ∀ a : Nat, (a < (γ0.vars "rt_hsd").toNat ∨ (γ0.vars "rt_hsd").toNat + 296 ≤ a) →
      a ≠ (γ0.vars "rt_count_ptr").toNat →
      (a < (γ0.vars "rt_output").toNat ∨ (γ0.vars "rt_output").toNat + (γ0.vars "rt_output_cap").toNat ≤ a) →
      c[a]?.getD 0 = (memory γ)[a]?.getD 0) :
    Compressed γ0 s (withMemory γ c) := by
  obtain ⟨hfr, hok, hcl, hle, hreg, hdec⟩ := h
  have hfr' := hfr
  obtain ⟨hpre, -, -, hlen, hsrc⟩ := hfr'
  layout hpre
  unfold Disjoint at dDs dSn dSo dDc dCn dCo
  refine ⟨frame_withMemory hfr hl ?_, hok, hcl, hle, ?_, hdec⟩
  · rw [← hsrc]
    refine region_congr (by rw [memory_withMemory, hl]) ?_
    intro a ha1 ha2
    rw [memory_withMemory]
    exact hag a (by omega) (by omega) (by omega)
  · refine Eq.trans ?_ hreg
    refine region_congr (by rw [memory_withMemory, hl]) ?_
    intro a ha1 ha2
    rw [memory_withMemory]
    exact hag a (by omega) (by omega) (by omega)

theorem compressed_facts {γ0 γ : GlobalState} {s : List Int} (h : Compressed γ0 s γ) :
    ByteString s ∧ (s.length : Int) ≤ γ0.vars "rt_compressed_cap" ∧
    region γ (γ0.vars "rt_compressed") s.length = s :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem decompressStart (γ0 : GlobalState) (s : List Int) :
    Step (Compressed γ0 s) (DecompressInv γ0 s)
      (CALL "heatshrink_decoder_reset" [G "rt_hsd"] ;; G "rt_sunk" ::= BV.lit 64 0 ;;
        G "rt_polled" ::= BV.lit 64 0) := by
  intro σ hc
  have hfr := hc.1
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr
  layout hpre
  obtain ⟨-, -, -, hhsd, -, -, -, -, -, -, -⟩ := fixed_facts hfix
  have blk : DecoderBlock σ.glob (γ0.vars "rt_hsd") :=
    ⟨by omega, by omega, by rw [decSize]; omega, by rw [decSize, hlen]; omega⟩
  have hcells : Dec.zero.cells.length = 296 := by
    rw [dec_cells_length]; simp only [Dec.zero, List.length_replicate]
  have hfits : (γ0.vars "rt_hsd").toNat + Dec.zero.cells.length ≤ (memory σ.glob).length := by
    rw [hcells, hlen]; omega
  refine WpD.seq_wp (WpD.call_void (vs := [γ0.vars "rt_hsd"]) rfl (by wp_eval [hhsd]) rfl rfl
    ?_ ?_)
  · show DecoderReset.spec.pre _ σ.glob
    exact blk
  · intro γ' hγ'
    simp only [DecoderReset.spec] at hγ'
    refine WpD.gassign_seq (v := 0) (by wp_eval) ?_
    refine WpD.gassign (v := 0) (by wp_eval) ?_
    show DecompressInv γ0 s (Globals.setVar (Globals.setVar γ' "rt_sunk" 0) "rt_polled" 0)
    subst hγ'
    have hdec : decOf (putDec σ.glob (γ0.vars "rt_hsd") Dec.zero) (γ0.vars "rt_hsd") = Dec.zero :=
      decOf_putDec blk (List.length_replicate ..) (List.length_replicate ..)
    have hc' : Compressed γ0 s (putDec σ.glob (γ0.vars "rt_hsd") Dec.zero) := by
      refine compressed_withMemory hc (by rw [putDecMem, writeBlock_length hfits]) ?_
      intro a ha _ _
      rw [putDecMem, getD_writeBlock_outside hfits (by rw [hcells]; exact ha)]
    unfold DecompressInv
    vsimp
    rw [hdec]
    have hz := decInv_reset
    refine ⟨compressed_setVar (by decide) (by decide) (by decide) (by decide)
      (compressed_setVar (by decide) (by decide) (by decide) (by decide) hc'),
      by omega, by omega, by omega, by omega, ?_, hz.2⟩
    simp only [region, Int.toNat_zero, List.take_zero]
    exact hz.1

theorem decompressSink (γ0 : GlobalState) (s : List Int) :
    Step (fun γ => DecompressInv γ0 s γ ∧ γ.vars "rt_sunk" < s.length)
      (AfterDecompressSink γ0 s) dSink := by
  intro σ ⟨⟨hc, hs0, hs1, hp0, hp1, hinv, hstuck⟩, hlt⟩
  have hfr := hc.1
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr
  layout hpre
  obtain ⟨hsb, hsle, hsreg⟩ := compressed_facts hc
  have hclv := hc.2.2.1
  obtain ⟨-, -, -, hhsd, -, -, hcompv, -, -, -, hcntv⟩ := fixed_facts hfix
  generalize hsunk : σ.glob.vars "rt_sunk" = sunk at *
  have blk : DecoderBlock σ.glob (γ0.vars "rt_hsd") :=
    ⟨by omega, by omega, by rw [decSize]; omega, by rw [decSize, hlen]; omega⟩
  have hsub : ((s.length : Int) - sunk) % 18446744073709551616 = s.length - sunk :=
    Int.emod_eq_of_lt (by omega) (by omega)
  unfold dSink
  refine WpD.seq_wp (WpD.lcall_returning
    (vs := [γ0.vars "rt_hsd", γ0.vars "rt_compressed" + sunk, s.length - sunk,
      γ0.vars "rt_count_ptr"]) rfl (by wp_eval [hhsd, hcompv, hclv, hcntv, hsunk, hsub]) rfl rfl
    ?_ ?_)
  · show DecoderSink.spec.pre _ σ.glob
    unfold Disjoint at dDc dDn dCn
    refine ⟨⟨blk, hinv.1⟩, by omega, by omega, ⟨by omega, by omega⟩,
      ⟨by omega, by omega, by rw [hlen]; omega⟩, ⟨by omega, by omega, by rw [hlen]; omega⟩, ?_⟩
    simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, and_true, decSize, List.forall_mem_nil, false_implies,
      implies_true]
    omega
  · intro v γ' hpost
    simp only [DecoderSink.spec] at hpost
    obtain ⟨hv, hγ'⟩ := hpost
    have hsrc' : region σ.glob (γ0.vars "rt_compressed" + sunk) (s.length - sunk) =
        s.drop sunk.toNat := by
      rw [region_drop (by omega) hs0 (by omega)]
      conv => rhs; rw [← hsreg]
    have hslen : ((region σ.glob (γ0.vars "rt_compressed" + sunk) (s.length - sunk)).length : Int)
        = s.length - sunk := by
      rw [region_length' (by omega) (by omega) (by rw [hlen]; omega)]; omega
    have hempty := (decStuck_finish hinv.1 hstuck).1
    obtain ⟨hr1, hc0, hc1, hinv'⟩ :=
      decInv_sink hinv hempty (by rw [hsrc']; exact byteString_drop hsb _) hslen
        (by omega) ⟨by omega, by omega⟩
    generalize hstep : DecoderModel.sink (decOf σ.glob (γ0.vars "rt_hsd"))
      (region σ.glob (γ0.vars "rt_compressed" + sunk) (s.length - sunk))
      (s.length - sunk) = step at hr1 hc0 hc1 hinv' hv hγ'
    rw [hsrc', take_take_drop] at hinv'
    have hil := hinv'.1.1
    have hwl := hinv'.1.2.1
    have hcells : step.2.1.cells.length = 296 := by rw [dec_cells_length, hil, hwl]
    have hfits : (γ0.vars "rt_hsd").toNat + step.2.1.cells.length ≤ (memory σ.glob).length := by
      rw [hcells, hlen]; omega
    have hcnt : (γ0.vars "rt_count_ptr").toNat <
        (putDecMem (memory σ.glob) (γ0.vars "rt_hsd") step.2.1).length := by
      rw [putDecMem, writeBlock_length hfits, hlen]; omega
    refine WpD.gassign (v := v) (by wp_eval) ?_
    show AfterDecompressSink γ0 s (Globals.setVar γ' "rt_res" v)
    subst hγ'
    unfold Disjoint at dDs dDn dSn dDc dCn dDo dOn
    have hlen' : ((putDecMem (memory σ.glob) (γ0.vars "rt_hsd") step.2.1).set
        (γ0.vars "rt_count_ptr").toNat step.2.2).length = (memory σ.glob).length := by
      rw [List.length_set, putDecMem, writeBlock_length hfits]
    have hmem : ∀ a : Nat, a ≠ (γ0.vars "rt_count_ptr").toNat →
        (a < (γ0.vars "rt_hsd").toNat ∨ (γ0.vars "rt_hsd").toNat + 296 ≤ a) →
        ((putDecMem (memory σ.glob) (γ0.vars "rt_hsd") step.2.1).set
          (γ0.vars "rt_count_ptr").toNat step.2.2)[a]?.getD 0 = (memory σ.glob)[a]?.getD 0 := by
      intro a ha hb
      rw [putDecMem]
      exact getD_set_writeBlock hfits (Ne.symm ha) (by rw [hcells]; exact hb)
    have hc' := compressed_withMemory hc hlen' (fun a h1 h2 _ => hmem a h2 h1)
    have hcell : cell (withMemory σ.glob ((putDecMem (memory σ.glob) (γ0.vars "rt_hsd") step.2.1).set
        (γ0.vars "rt_count_ptr").toNat step.2.2)) (γ0.vars "rt_count_ptr") = step.2.2 := by
      rw [cell, memory_withMemory, List.getD_eq_getElem?_getD, Lib.getD_set_self hcnt]
    have hdec : decOf (withMemory σ.glob ((putDecMem (memory σ.glob) (γ0.vars "rt_hsd") step.2.1).set
        (γ0.vars "rt_count_ptr").toNat step.2.2)) (γ0.vars "rt_hsd") = step.2.1 := by
      have h1 : decOf (withMemory σ.glob ((putDecMem (memory σ.glob) (γ0.vars "rt_hsd") step.2.1).set
          (γ0.vars "rt_count_ptr").toNat step.2.2)) (γ0.vars "rt_hsd") =
          decOf (putDec σ.glob (γ0.vars "rt_hsd") step.2.1) (γ0.vars "rt_hsd") := by
        unfold decOf
        congr 1
        refine region_congr (by rw [memory_withMemory, hlen', putDec, memory_withMemory, putDecMem,
          writeBlock_length hfits]) ?_
        intro a ha1 ha2
        rw [decSize] at ha2
        rw [memory_withMemory, putDec, memory_withMemory, Lib.getD_set_ne (by omega)]
      rw [h1, decOf_putDec blk hil hwl]
    have hregc : region (withMemory σ.glob ((putDecMem (memory σ.glob) (γ0.vars "rt_hsd") step.2.1).set
        (γ0.vars "rt_count_ptr").toNat step.2.2)) (γ0.vars "rt_output") (σ.glob.vars "rt_polled") =
        region σ.glob (γ0.vars "rt_output") (σ.glob.vars "rt_polled") := by
      refine region_congr (by rw [memory_withMemory, hlen']) ?_
      intro a ha1 ha2
      rw [memory_withMemory]
      exact hmem a (by omega) (by omega)
    unfold AfterDecompressSink
    vsimp
    simp only [hsunk]
    rw [hcell, hdec, hregc, show (sunk + step.2.2).toNat = sunk.toNat + step.2.2.toNat by omega]
    exact ⟨compressed_setVar (by decide) (by decide) (by decide) (by decide) hc', by rw [hv, hr1],
      hs0, hlt, hc0, by omega, hp0, hp1, hinv'⟩

theorem decompressCount (γ0 : GlobalState) (s : List Int) :
    Step (AfterDecompressSink γ0 s) (BeforeDecompressPoll γ0 s) (dCount ;; G "rt_res" ::= 1) := by
  intro σ ⟨hc, hres, hs0, hslt, ht0, hst, hp0, hp1, hinv⟩
  have hfr := hc.1
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr
  layout hpre
  obtain ⟨hsb, hsle, hsreg⟩ := compressed_facts hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcntv⟩ := fixed_facts hfix
  generalize hsunk : σ.glob.vars "rt_sunk" = sunk at *
  generalize htk : cell σ.glob (γ0.vars "rt_count_ptr") = taken at *
  have hrd : (σ.glob.arrs "mem")[(γ0.vars "rt_count_ptr").toNat]?.getD 0 = taken := by
    rw [← htk, cell, List.getD_eq_getElem?_getD]; rfl
  have hm1 : (sunk + taken) % 18446744073709551616 = sunk + taken :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hml : (γ0.vars "rt_count_ptr").toNat < (σ.glob.arrs "mem").length := by
    show _ < (memory σ.glob).length
    rw [hlen]; omega
  unfold dCount
  refine WpD.gassign_seq (v := sunk + taken) (by wp_eval_omega [hsunk, hcntv, hrd, hm1]) ?_
  refine WpD.gassign (v := 1) (by wp_eval) ?_
  show BeforeDecompressPoll γ0 s (Globals.setVar (Globals.setVar σ.glob "rt_sunk" (sunk + taken)) "rt_res" 1)
  unfold BeforeDecompressPoll
  vsimp
  exact ⟨compressed_setVar (by decide) (by decide) (by decide) (by decide)
    (compressed_setVar (by decide) (by decide) (by decide) (by decide) hc), rfl, by omega, by omega,
    hp0, hp1, hinv⟩

theorem decompressPollOnce (γ0 : GlobalState) (s : List Int) :
    Step (BeforeDecompressPoll γ0 s) (AfterDecompressPoll γ0 s) dPollBody := by
  intro σ ⟨hc, hres, hs0, hs1, hp0, hp1, hinv⟩
  have hfr := hc.1
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr
  layout hpre
  have hdecodes := hc.2.2.2.2.2
  obtain ⟨-, -, -, hhsd, -, -, -, -, houtv, hocv, hcntv⟩ := fixed_facts hfix
  generalize hpol : σ.glob.vars "rt_polled" = polled at *
  generalize hsk : σ.glob.vars "rt_sunk" = sunk at *
  have blk : DecoderBlock σ.glob (γ0.vars "rt_hsd") :=
    ⟨by omega, by omega, by rw [decSize]; omega, by rw [decSize, hlen]; omega⟩
  have hout : (region σ.glob (γ0.vars "rt_output") polled).length = polled.toNat :=
    region_length' (by omega) hp0 (by rw [hlen]; omega)
  have hsl : ((sourceBytes γ0).length : Int) = γ0.vars "rt_source_len" := by
    rw [sourceBytes, region_length' (by omega) hn0 (by omega)]; omega
  have hsub : (γ0.vars "rt_output_cap" - polled) % 18446744073709551616 =
      γ0.vars "rt_output_cap" - polled := Int.emod_eq_of_lt (by omega) (by omega)
  have hfed : s.take sunk.toNat <+: s := List.take_prefix _ _
  unfold dPollBody
  refine WpD.seq_assoc ?_
  refine WpD.seq_wp (WpD.lcall_returning
    (vs := [γ0.vars "rt_hsd", γ0.vars "rt_output" + polled, γ0.vars "rt_output_cap" - polled,
      γ0.vars "rt_count_ptr"]) rfl (by wp_eval [hhsd, houtv, hocv, hcntv, hpol, hsub]) rfl rfl
    ?_ ?_)
  · show DecoderPoll.spec.pre _ σ.glob
    unfold Disjoint at dDo dDn dOn
    refine ⟨⟨blk, hinv.1⟩, by omega, by omega,
      ⟨⟨by omega, by omega, by rw [hlen]; omega⟩, ⟨by omega, by omega, by rw [hlen]; omega⟩,
        ⟨by omega, by omega⟩, ?_⟩⟩
    simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, and_true, decSize, List.forall_mem_nil, false_implies,
      implies_true]
    omega
  · intro v γ' hpost
    simp only [DecoderPoll.spec] at hpost
    obtain ⟨d, bytes, hrun, hγ'⟩ := hpost
    obtain ⟨hr, hinv', hstuck'⟩ :=
      decInv_run hrun (out := region σ.glob (γ0.vars "rt_output") polled) (by simpa using hinv)
        hfed hdecodes (by simp; omega) ⟨by omega, by omega⟩ (by rw [hout, hsl]; omega)
    have hil := hinv'.1.1
    have hwl := hinv'.1.2.1
    have hcells : d.cells.length = 296 := by rw [dec_cells_length, hil, hwl]
    have hpre' := decInv_prefix hinv' hfed hdecodes
    have hpend : 0 ≤ decPendingOutput d := by
      unfold decPendingOutput; split
      · exact hinv'.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · omega
    simp only [List.length_append, hout, hsl] at hpre'
    have hbig : polled + bytes.length ≤ γ0.vars "rt_source_len" := by omega
    have hbytes : ByteString bytes := fun x hx => hinv'.2.2.1 x (List.mem_append_right _ hx)
    unfold Disjoint at dDo dDn dOn dDs dSo dSn dDc dCo dCn
    obtain ⟨clen, cother, cblock, ccnt, cbytes⟩ :=
      poll_memory (m := memory σ.glob) (cells := d.cells) (bytes := bytes)
        (contents := emitBytes ((putDecMem (memory σ.glob) (γ0.vars "rt_hsd") d).set
          (γ0.vars "rt_count_ptr").toNat 0) (γ0.vars "rt_output" + polled) (γ0.vars "rt_count_ptr") bytes)
        (b := γ0.vars "rt_hsd") (cnt := γ0.vars "rt_count_ptr") (buf := γ0.vars "rt_output" + polled)
        (bound := ((memory σ.glob).length : Int)) (by rw [hcells, hlen]; omega) (by omega) (by omega)
        (by rw [hlen]; omega) (by omega) (by rw [hlen]; omega) (by omega)
        (by unfold Disjoint; rw [hcells]; omega) (by unfold Disjoint; rw [hcells]; omega)
        (by unfold Disjoint; omega) ⟨rfl, fun _ _ => rfl⟩ (by rw [hcells, hlen]; omega)
        (by rw [hlen]; omega) (by rw [hlen]; omega)
    generalize hcon : emitBytes ((putDecMem (memory σ.glob) (γ0.vars "rt_hsd") d).set
      (γ0.vars "rt_count_ptr").toNat 0) (γ0.vars "rt_output" + polled) (γ0.vars "rt_count_ptr") bytes =
      contents at clen cother cblock ccnt cbytes hγ'
    subst hγ'
    have harr : (withMemory σ.glob contents).arrs "mem" = contents := memory_withMemory _ _
    have hm : (polled + (bytes.length : Int)) % 18446744073709551616 = polled + bytes.length :=
      Int.emod_eq_of_lt (by omega) (by omega)
    refine WpD.gassign_seq (v := v) (by wp_eval) ?_
    refine WpD.gassign (v := polled + bytes.length)
      (by wp_eval_omega [withMemory_vars', harr, hpol, hcntv, ccnt, hm, clen, hlen]) ?_
    show AfterDecompressPoll γ0 s (Globals.setVar (Globals.setVar (withMemory σ.glob contents) "rt_res" v)
      "rt_polled" (polled + bytes.length))
    have hc' : Compressed γ0 s (withMemory σ.glob contents) := by
      refine compressed_withMemory hc clen ?_
      intro a h1 h2 h3
      by_cases hab : a < (memory σ.glob).length
      · exact cother a (by omega) h2 (by omega) (by rw [hcells]; exact h1)
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have hdec : decOf (withMemory σ.glob contents) (γ0.vars "rt_hsd") = d := by
      have h1 : decOf (withMemory σ.glob contents) (γ0.vars "rt_hsd") =
          decOf (putDec σ.glob (γ0.vars "rt_hsd") d) (γ0.vars "rt_hsd") := by
        unfold decOf
        congr 1
        refine region_congr (by rw [memory_withMemory, clen, putDec, memory_withMemory, putDecMem,
          writeBlock_length (by rw [hcells, hlen]; omega)]) ?_
        intro a ha1 ha2
        rw [decSize] at ha2
        rw [memory_withMemory, putDec, memory_withMemory, putDecMem,
          show a = (γ0.vars "rt_hsd").toNat + (a - (γ0.vars "rt_hsd").toNat) by omega,
          cblock _ (by rw [hcells]; omega),
          getD_writeBlock_inside (by rw [hcells, hlen]; omega) (by rw [hcells]; omega)]
      rw [h1, decOf_putDec blk hil hwl]
    have hrego : region (withMemory σ.glob contents) (γ0.vars "rt_output") (polled + bytes.length) =
        region σ.glob (γ0.vars "rt_output") polled ++ bytes := by
      rw [region_append (by omega) hp0 (by omega)]
      congr 1
      · refine region_congr (by rw [memory_withMemory, clen]) ?_
        intro a ha1 ha2
        rw [memory_withMemory]
        exact cother a (by rw [hlen]; omega) (by omega) (by omega) (by rw [hcells]; omega)
      · unfold region
        rw [memory_withMemory, Int.toNat_natCast, cbytes, byteString_norm hbytes]
    unfold AfterDecompressPoll
    vsimp
    simp only [hsk]
    rw [hdec, hrego]
    exact ⟨compressed_setVar (by decide) (by decide) (by decide) (by decide)
      (compressed_setVar (by decide) (by decide) (by decide) (by decide) hc'), hr, hs0, hs1,
      by omega, hbig, hinv', hstuck'⟩

theorem decompressPollLoop (γ0 : GlobalState) (s : List Int) :
    Step (BeforeDecompressPoll γ0 s) (AfterDecompressPoll γ0 s) dPollLoop := by
  refine Step.pre (fun γ h => Or.inl h)
    (Step.loop (I := fun γ => BeforeDecompressPoll γ0 s γ ∨ AfterDecompressPoll γ0 s γ)
      (B := BeforeDecompressPoll γ0 s) ?_ (Step.post (decompressPollOnce γ0 s) (fun γ h => Or.inr h)))
  intro σ h
  rcases h with h | h
  · refine ⟨true, ?_, fun _ => h, fun h' => absurd h' (by decide)⟩
    have := h.2.1
    wp_eval [this]; rfl
  · refine ⟨false, ?_, fun h' => absurd h' (by decide), fun _ => h⟩
    have := h.2.1
    wp_eval [this]; decide

theorem decompressClose (γ0 : GlobalState) (s : List Int) :
    Step (AfterDecompressPoll γ0 s) (DecompressInv γ0 s) (WHEN (G "rt_res" !=? 0) (G "rt_ok" ::= 0)) := by
  intro σ ⟨hc, hres, hs0, hs1, hp0, hp1, hinv, hstuck⟩
  exact WpD.ite_false (by wp_eval [hres]; decide) (WpD.skip ⟨hc, hs0, hs1, hp0, hp1, hinv, hstuck⟩)

theorem decompressBody (γ0 : GlobalState) (s : List Int) :
    Step (fun γ => DecompressInv γ0 s γ ∧ γ.vars "rt_sunk" < s.length) (DecompressInv γ0 s) dBody := by
  refine Step.seq (decompressSink γ0 s) (Step.ite (P1 := fun _ => False) (P2 := AfterDecompressSink γ0 s) ?_
    Step.none (Step.snoc2 (decompressCount γ0 s) (Step.seq (decompressPollLoop γ0 s) (decompressClose γ0 s))))
  intro σ h
  have := h.2.1
  exact ⟨false, by wp_eval [this]; decide, fun h' => absurd h' (by decide), fun _ => h⟩

theorem decompressLoop (γ0 : GlobalState) (s : List Int) :
    Step (DecompressInv γ0 s) (fun γ => DecompressInv γ0 s γ ∧ γ.vars "rt_sunk" = s.length) dLoop := by
  refine Step.loop ?_ (decompressBody γ0 s)
  intro σ h
  obtain ⟨hc, hs0, hs1, -⟩ := id h
  have hfr := hc.1
  obtain ⟨hpre, -, -, -, -⟩ := hfr
  layout hpre
  have hok := hc.2.1
  have hclv := hc.2.2.1
  have hsle := hc.2.2.2.1
  have hm1 : σ.glob.vars "rt_sunk" % 18446744073709551616 = σ.glob.vars "rt_sunk" :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hm2 : (s.length : Int) % 18446744073709551616 = s.length :=
    Int.emod_eq_of_lt (by omega) (by omega)
  by_cases hlt : σ.glob.vars "rt_sunk" < s.length
  · exact ⟨true, by unfold dGuard; wp_eval [hclv, hm1, hm2, hok, hlt], fun _ => ⟨h, hlt⟩,
      fun h' => absurd h' (by decide)⟩
  · exact ⟨false, by unfold dGuard; wp_eval [hclv, hm1, hm2, hok, hlt], fun h' => absurd h' (by decide),
      fun _ => ⟨h, by omega⟩⟩

theorem decompressFinish (γ0 : GlobalState) (s : List Int) :
    Step (fun γ => DecompressInv γ0 s γ ∧ γ.vars "rt_sunk" = s.length) (roundTripPost γ0) dFinish := by
  intro σ ⟨⟨hc, hs0, hs1, hp0, hp1, hinv, hstuck⟩, heq⟩
  have hfr := hc.1
  obtain ⟨hpre, hfix, hheap, hlen, hsrc⟩ := hfr
  layout hpre
  obtain ⟨hok, hclv, hsle, -, hdecodes⟩ := hc.2
  obtain ⟨-, -, -, hhsd, -, -, -, -, -, -, -⟩ := fixed_facts hfix
  have blk : DecoderBlock σ.glob (γ0.vars "rt_hsd") :=
    ⟨by omega, by omega, by rw [decSize]; omega, by rw [decSize, hlen]; omega⟩
  rw [heq, List.take_of_length_le (by omega)] at hinv
  have hfin := decInv_final hinv hstuck
  have hout : region σ.glob (γ0.vars "rt_output") (σ.glob.vars "rt_polled") = sourceBytes γ0 := by
    rw [← hfin]; exact hdecodes.2.1
  have hsl : ((sourceBytes γ0).length : Int) = γ0.vars "rt_source_len" := by
    rw [sourceBytes, region_length' (by omega) hn0 (by omega)]; omega
  have hol : ((region σ.glob (γ0.vars "rt_output") (σ.glob.vars "rt_polled")).length : Int) =
      σ.glob.vars "rt_polled" := by
    rw [region_length' (by omega) hp0 (by rw [hlen]; omega)]; omega
  have hpn : σ.glob.vars "rt_polled" = γ0.vars "rt_source_len" := by
    rw [← hol, ← hsl, hout]
  unfold dFinish
  refine WpD.seq_assoc ?_
  refine WpD.seq_wp (WpD.lcall_returning (vs := [γ0.vars "rt_hsd"]) rfl (by wp_eval [hhsd]) rfl rfl
    ?_ ?_)
  · show DecoderFinish.spec.pre _ _
    exact blk
  · intro v γ' hpost
    simp only [DecoderFinish.spec] at hpost
    obtain ⟨hv, hγ'⟩ := hpost
    have hv0 : v = 0 := by rw [hv]; exact (decStuck_finish hinv.1 hstuck).2
    subst hγ'
    refine WpD.gassign_seq (v := v) (by wp_eval) ?_
    refine WpD.ite_false_seq (by wp_eval [hv0]) (WpD.skip_seq ?_)
    refine WpD.gassign (v := σ.glob.vars "rt_polled") (by wp_eval) ?_
    show roundTripPost γ0 (Globals.setVar (Globals.setVar σ.glob "rt_res" v) "rt_output_len"
      (σ.glob.vars "rt_polled"))
    unfold roundTripPost
    vsimp
    refine ⟨hok, by omega, hpn, ?_, ?_⟩
    · exact hsrc
    · exact hout

theorem decompressPhase (γ0 : GlobalState) (s : List Int) :
    Step (Compressed γ0 s) (roundTripPost γ0)
      (CALL "heatshrink_decoder_reset" [G "rt_hsd"] ;; G "rt_sunk" ::= BV.lit 64 0 ;;
        G "rt_polled" ::= BV.lit 64 0 ;; dLoop ;; dFinish) :=
  Step.snoc3 (decompressStart γ0 s) (Step.seq (decompressLoop γ0 s) (decompressFinish γ0 s))

theorem main_wp : ProgramWp CT LHL.Bench.ClibMain.HeatshrinkMain.spec LHL.Bench.ClibMain.HeatshrinkMain.program := by
  refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩
  show WpD PT CT roundTripProgramMain _ σ₀
  rw [main_eq]
  have h := Step.snoc2 (arenaStart σ₀.glob) (Step.seq (compressPhase σ₀.glob)
    (Step.exists fun s => decompressPhase σ₀.glob s)) σ₀ ⟨rfl, hpre⟩
  refine h.conseq ?_
  intro e he
  cases e with
  | ok τ => exact he
  | ret _ _ => exact he.elim

end MainProof
end HS

theorem heatshrinkMain_ok :
    LHL.WP.ProgramWp (specContracts LHL.Bench.ClibMain.HeatshrinkMain.program.table Heatshrink.Specs.contractTable) LHL.Bench.ClibMain.HeatshrinkMain.spec LHL.Bench.ClibMain.HeatshrinkMain.program :=
  HS.MainProof.main_wp
