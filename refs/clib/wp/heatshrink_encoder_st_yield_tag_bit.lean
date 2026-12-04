set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem bvT_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp [BV.binaryTotal, Lib.bvBinop_add]

theorem bvT_sub (w : Nat) (a b : Int) : BV.binaryTotal w .sub a b = (a - b) % 2 ^ w := by
  simp [BV.binaryTotal, Lib.bvBinop_sub]

theorem bvR_ult (w : Nat) (a b : Int) :
    BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) := Lib.bvCmp_ult

theorem memory_withMemory (state : Globals) (c : List Int) : memory (withMemory state c) = c := by
  simp [memory, withMemory, Globals.putArr, upd]

theorem withMemory_withMemory (state : Globals) (c d : List Int) :
    withMemory (withMemory state c) d = withMemory state d := by
  simp only [withMemory, Globals.putArr]
  congr 1; funext a; simp [upd]; split <;> rfl

theorem withMemory_self (state : Globals) : withMemory state (memory state) = state := by
  simp only [withMemory, Globals.putArr, memory]
  congr 1; funext a; simp only [upd]; split <;> simp_all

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

theorem writeBlock_set {contents cells : List Int} {base : Int} {index : Nat} {value : Int}
    (inside : index < cells.length) (fits : base.toNat + cells.length ≤ contents.length) :
    writeBlock contents base (cells.set index value) =
      (writeBlock contents base cells).set (base.toNat + index) value := by
  have prefix_length : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  unfold writeBlock
  rw [List.length_set, List.append_assoc, List.append_assoc,
    List.set_append_right _ _ (by omega), prefix_length, Nat.add_sub_cancel_left,
    List.set_append_left _ _ inside]

/-- A store outside a written block commutes with writing it. -/
theorem set_writeBlock {contents cells : List Int} {base : Int} {address : Nat} {value : Int}
    (fits : base.toNat + cells.length ≤ contents.length)
    (outside : address < base.toNat ∨ base.toNat + cells.length ≤ address) :
    (writeBlock contents base cells).set address value =
      writeBlock (contents.set address value) base cells := by
  apply List.ext_getElem?
  intro index
  have prefixLength : min base.toNat contents.length = base.toNat := by omega
  simp only [writeBlock, List.getElem?_set, List.getElem?_append, List.length_append,
    List.length_take, List.length_set, List.getElem?_take, List.getElem?_drop, List.length_drop,
    prefixLength]
  repeat' split
  all_goals first | rfl | omega | (congr 2; omega)

theorem writeBlock_region_self {state : Globals} {base length : Int}
    (valid : RegionValid state base length) :
    writeBlock (memory state) base (region state base length) = memory state := by
  obtain ⟨_, _, fits⟩ := valid
  have length_eq : (region state base length).length = length.toNat := by
    simp only [region, List.length_take, List.length_drop]
    omega
  unfold writeBlock
  rw [length_eq, List.append_assoc, region, ← List.drop_drop, List.take_append_drop,
    List.take_append_drop]

theorem glob_put {g γ : GlobalState} {m X : List Int} (h : g = withMemory γ m) :
    ({ vars := g.vars, arrs := upd g.arrs "mem" X } : GlobalState) = withMemory γ X := by
  subst h; simp [withMemory, Globals.putArr, Lib.upd_upd_same]

theorem mem_of_glob {g γ : GlobalState} {m : List Int} (h : g = withMemory γ m) :
    g.arrs "mem" = m := by
  have := congrArg memory h; rwa [memory_withMemory] at this

theorem encSize : Encoder.size = 1035 := by decide

theorem enc_cells_length (e : Enc) : e.cells.length = 11 + e.index.length + e.buffer.length := by
  simp [Enc.cells]; omega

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

theorem putEncMem_encOf {state : Globals} {hse : Int} (block : EncoderBlock state hse) :
    putEncMem (memory state) hse (encOf state hse) = memory state := by
  have cells_eq := (encOf_lengths block).2.2
  unfold putEncMem
  rw [cells_eq]
  exact writeBlock_region_self block.2

theorem putEnc_encOf {state : Globals} {hse : Int} (block : EncoderBlock state hse) :
    putEnc state hse (encOf state hse) = state := by
  unfold putEnc; rw [putEncMem_encOf block, withMemory_self]

theorem add64_one {position : Int} (nonnegative : 0 ≤ position)
    (below : position + 1 < 18446744073709551616) :
    BV.binaryTotal 64 .add position 1 = position + 1 := by
  rw [bvT_add, show (2 : Int) ^ 64 = 18446744073709551616 by rfl]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem emitBytes_writeBlock {contents cells bytes : List Int} {base buf outputSize : Int}
    (fits : base.toNat + cells.length ≤ contents.length)
    (counterInside : 0 ≤ outputSize ∧ outputSize.toNat < contents.length)
    (counterApart : Disjoint base cells.length outputSize 1)
    (countRange : 0 ≤ contents.getD outputSize.toNat 0 ∧
      contents.getD outputSize.toNat 0 + bytes.length < 18446744073709551616)
    (bytesInside : 0 ≤ buf + contents.getD outputSize.toNat 0 ∧
      (buf + contents.getD outputSize.toNat 0).toNat + bytes.length ≤ contents.length)
    (bytesApart : Disjoint base cells.length (buf + contents.getD outputSize.toNat 0) bytes.length)
    (counterNotBytes : Disjoint outputSize 1 (buf + contents.getD outputSize.toNat 0) bytes.length)
    (baseNonneg : 0 ≤ base) :
    emitBytes (writeBlock contents base cells) buf outputSize bytes =
      writeBlock (emitBytes contents buf outputSize bytes) base cells := by
  induction bytes generalizing contents with
  | nil => rfl
  | cons value rest ih =>
    unfold Disjoint at counterApart bytesApart counterNotBytes
    simp only [List.length_cons] at countRange bytesInside bytesApart counterNotBytes
    have counterOutside : outputSize.toNat < base.toNat ∨ base.toNat + cells.length ≤ outputSize.toNat := by
      omega
    have positionOutside : (buf + contents.getD outputSize.toNat 0).toNat < base.toNat ∨
        base.toNat + cells.length ≤ (buf + contents.getD outputSize.toNat 0).toNat := by
      omega
    have positionNotCounter : (buf + contents.getD outputSize.toNat 0).toNat ≠ outputSize.toNat := by
      omega
    have emitLength : (emitByte contents buf outputSize value).length = contents.length := by
      simp only [emitByte, List.length_set]
    have emitCounter : (emitByte contents buf outputSize value).getD outputSize.toNat 0 =
        contents.getD outputSize.toNat 0 + 1 := by
      simp only [emitByte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne positionNotCounter,
        List.getElem?_set_self counterInside.2, Option.getD_some]
      exact add64_one countRange.1 (by omega)
    have stepCommutes : emitByte (writeBlock contents base cells) buf outputSize value =
        writeBlock (emitByte contents buf outputSize value) base cells := by
      unfold emitByte
      dsimp only
      have hr : (writeBlock contents base cells).getD outputSize.toNat 0 =
          contents.getD outputSize.toNat 0 := by
        simp only [List.getD_eq_getElem?_getD]; exact getD_writeBlock_outside fits counterOutside
      rw [hr, set_writeBlock fits counterOutside,
        set_writeBlock (by rw [List.length_set]; exact fits) positionOutside]
    show emitBytes (emitByte (writeBlock contents base cells) buf outputSize value) buf outputSize rest =
      writeBlock (emitBytes (emitByte contents buf outputSize value) buf outputSize rest) base cells
    rw [stepCommutes]
    apply ih <;> simp only [emitLength, emitCounter, Disjoint] <;> omega

theorem store_seq_g {F : ProcTable} {Γ : Contracts} {σ : State} {idx val : Expr} {c : Cmd}
    {Q : Exit → Prop} {i v : Int} {g' : GlobalState}
    (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v) (h0 : 0 ≤ i)
    (hlt : i.toNat < (σ.glob.arrs "mem").length)
    (hg' : ({ vars := σ.glob.vars, arrs := upd σ.glob.arrs "mem" ((σ.glob.arrs "mem").set i.toNat v) } :
      GlobalState) = g')
    (k : WpD F Γ c Q ⟨g', σ.loc⟩) : WpD F Γ (.seq (.store "mem" idx val) c) Q σ := by
  refine WpD.store_seq hi hv h0 hlt ?_
  rw [updArr_def, hg']; exact k

end HS
namespace HS
open LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

theorem bvx_and (w : Nat) (a b : Int) :
    BV.binaryTotal w .and a b = (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_and]

theorem bvx_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_or]

namespace Format

/-- The eight bits of a byte, most significant first. -/
def byteBits (byte : Int) : List Bool :=
  [7, 6, 5, 4, 3, 2, 1, 0].map fun shift => byte.toNat.testBit shift

/-- The bits of a byte stream, each byte most significant bit first. -/
def streamBits (bytes : List Int) : List Bool := bytes.flatMap byteBits

/-- The low `width` bits of `value`, most significant first. -/
def natBits (width value : Nat) : List Bool :=
  (List.range width).reverse.map value.testBit

theorem byteBits_natBits {byte : Int} (nonneg : 0 ≤ byte) (below : byte < 256) :
    byteBits byte = natBits 8 byte.toNat := by
  simp [byteBits, natBits, List.range_succ]

theorem natBits_length (width value : Nat) : (natBits width value).length = width := by
  simp [natBits]

end Format
section EncFactsSection
open HS.Format LHL.Bench.Clib.Heatshrink.IntermediateSpecs.EncoderModel

/-- The number of bits already placed in `current_byte`: those above
`bit_index`. -/
def encBitsFilled (bitIndex : Int) : Nat := 7 - Nat.log2 bitIndex.toNat

/-- The bits already placed in `current_byte`, in order. -/
def encPendingBits (e : Enc) : List Bool :=
  (byteBits e.currentByte).take (encBitsFilled e.bitIndex)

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

end EncFactsSection
end HS
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

theorem enc_len {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512) :
    (g.arrs "mem").length = (memory γ).length := by
  rw [mem_of_glob hg, putEncMem, writeBlock_length]
  rw [enc_cells_length, hl.1, hl.2]; have := blk.2.2.2; rw [encSize] at this; simpa using this

theorem enc_rd {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (k : Nat) (hk : k < 1035) :
    (g.arrs "mem")[(hse + k).toNat]?.getD 0 = e.cells[k]?.getD 0 := by
  have fit := blk.2.2.2; rw [encSize] at fit
  rw [mem_of_glob hg, putEncMem, show (hse + k).toNat = hse.toNat + k by have := blk.2.1; omega]
  exact getD_writeBlock_inside (by rw [enc_cells_length, hl.1, hl.2]; simpa using fit)
    (by rw [enc_cells_length, hl.1, hl.2]; omega)

theorem enc_st {g γ : GlobalState} {hse : Int} {e e' : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    {i v : Int} (k : Nat) (hk : k < 1035) (hi : i = hse + k) (hc : e'.cells = e.cells.set k v) :
    ({ vars := g.vars, arrs := upd g.arrs "mem" ((g.arrs "mem").set i.toNat v) } : GlobalState) =
      putEnc γ hse e' := by
  have fit := blk.2.2.2; rw [encSize] at fit
  have h1 := glob_put (X := (g.arrs "mem").set i.toNat v) hg
  rw [h1, putEnc, mem_of_glob hg, putEncMem, putEncMem, hc,
    writeBlock_set (by rw [enc_cells_length, hl.1, hl.2]; omega)
      (by rw [enc_cells_length, hl.1, hl.2]; simpa using fit)]
  congr 3; have := blk.2.1; omega

theorem enc_set_4 (e : Enc) (v : Int) : { e with outgoingBits := v }.cells = e.cells.set 4 v := by
  simp [Enc.cells]

theorem enc_set_5 (e : Enc) (v : Int) :
    { e with outgoingBitsCount := v }.cells = e.cells.set 5 v := by
  simp [Enc.cells]

theorem enc_fields {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512) :
    (g.arrs "mem").length = (memory γ).length ∧
    (g.arrs "mem")[(hse + 0).toNat]?.getD 0 = e.inputSize ∧
    (g.arrs "mem")[hse.toNat]?.getD 0 = e.inputSize ∧
    (g.arrs "mem")[(hse + 1).toNat]?.getD 0 = e.matchScanIndex ∧
    (g.arrs "mem")[(hse + 2).toNat]?.getD 0 = e.matchLength ∧
    (g.arrs "mem")[(hse + 3).toNat]?.getD 0 = e.matchPos ∧
    (g.arrs "mem")[(hse + 4).toNat]?.getD 0 = e.outgoingBits ∧
    (g.arrs "mem")[(hse + 5).toNat]?.getD 0 = e.outgoingBitsCount ∧
    (g.arrs "mem")[(hse + 6).toNat]?.getD 0 = e.flags ∧
    (g.arrs "mem")[(hse + 7).toNat]?.getD 0 = e.state ∧
    (g.arrs "mem")[(hse + 8).toNat]?.getD 0 = e.currentByte ∧
    (g.arrs "mem")[(hse + 9).toNat]?.getD 0 = e.bitIndex := by
  have h0 := blk.2.1
  refine ⟨enc_len hg blk hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Enc.cells] using enc_rd hg blk hl 0 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 0 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 1 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 2 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 3 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 4 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 5 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 6 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 7 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 8 (by omega)
  · simpa [Enc.cells] using enc_rd hg blk hl 9 (by omega)

theorem ex_emitBytes_length : ∀ (c : List Int) (buf os : Int) (bytes : List Int),
    (emitBytes c buf os bytes).length = c.length
  | _, _, _, [] => rfl
  | c, buf, os, x :: rest => by
      rw [emitBytes, ex_emitBytes_length]; simp [emitByte]

theorem ex_encBlock_withMemory {γ : GlobalState} {hse : Int} {m : List Int}
    (blk : EncoderBlock γ hse) (h : m.length = (memory γ).length) :
    EncoderBlock (withMemory γ m) hse := by
  obtain ⟨h1, h2, h3, h4⟩ := blk
  exact ⟨h1, h2, h3, by rw [memory_withMemory, h]; exact h4⟩

theorem ex_oa {γ : GlobalState} {hse buf bufSize os : Int}
    (h : OutputArea γ hse Encoder.size buf bufSize os) :
    0 ≤ buf ∧ 0 ≤ bufSize ∧ buf.toNat + bufSize.toNat ≤ (memory γ).length ∧ 0 ≤ os ∧
      os.toNat + 1 ≤ (memory γ).length ∧ bufSize < 18446744073709551616 ∧
      (hse + 1035 ≤ buf ∨ buf + bufSize ≤ hse) ∧ (hse + 1035 ≤ os ∨ os + 1 ≤ hse) ∧
      (buf + bufSize ≤ os ∨ os + 1 ≤ buf) := by
  obtain ⟨⟨a, b, c⟩, ⟨d, -, f⟩, ⟨-, g⟩, hd⟩ := h
  simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, encSize, Int.toNat_one] at hd f
  omega

/-- The block written over memory with bytes emitted is the bytes emitted over
the block written, when the bytes land in the output buffer. -/
theorem ex_final_emit {γ : GlobalState} {hse buf bufSize os : Int} {e : Enc} {p : List Int}
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (hoa : OutputArea γ hse Encoder.size buf bufSize os)
    (hc0 : 0 ≤ cell γ os) (hroom : cell γ os + p.length ≤ bufSize) :
    putEnc (withMemory γ (emitBytes (memory γ) buf os p)) hse e =
      withMemory γ (encoderOutputMemory γ hse e buf os p) := by
  obtain ⟨hb0, hbs0, hbfit, ho0, hofit, hbs, d1, d2, d3⟩ := ex_oa hoa
  have fit := blk.2.2.2; rw [encSize] at fit
  have h1 := blk.1
  have hcl : e.cells.length = 1035 := by rw [enc_cells_length, hl.1, hl.2]
  simp only [cell, List.getD_eq_getElem?_getD] at hc0 hroom
  rw [putEnc, memory_withMemory, withMemory_withMemory, encoderOutputMemory, putEncMem, putEncMem,
    emitBytes_writeBlock]
  · rw [hcl]; simpa using fit
  · omega
  · unfold Disjoint; rw [hcl]; omega
  · simp only [List.getD_eq_getElem?_getD]; omega
  · simp only [List.getD_eq_getElem?_getD]; omega
  · unfold Disjoint; rw [hcl]; simp only [List.getD_eq_getElem?_getD]; omega
  · unfold Disjoint; simp only [List.getD_eq_getElem?_getD]; omega
  · omega

/-- The encoder with its current byte and bit index replaced. -/
def exWB (e : Enc) (c b : Int) : Enc := { e with currentByte := c, bitIndex := b }

/-- After a call of `push_bits` (or `add_tag_bit`): the block written over the
memory with the pushed bytes emitted. -/
theorem ex_after_push {γ γ' : GlobalState} {hse buf bufSize os count bits : Int}
    (blk : EncoderBlock γ hse) (wf : EncWf (encOf γ hse))
    (hoa : OutputArea γ hse Encoder.size buf bufSize os) (hc0 : 0 ≤ cell γ os)
    (hlt : cell γ os < bufSize) (hcnt : 0 ≤ count ∧ count ≤ 8) (hbits : 0 ≤ bits ∧ bits < 256)
    (h : γ' = withMemory γ (encoderOutputMemory γ hse
      (EncoderModel.pushBits (encOf γ hse) count bits).1 buf os
      (EncoderModel.pushBits (encOf γ hse) count bits).2)) :
    γ' = putEnc (withMemory γ (emitBytes (memory γ) buf os
        (EncoderModel.pushBits (encOf γ hse) count bits).2)) hse
        (EncoderModel.pushBits (encOf γ hse) count bits).1 ∧
      (EncoderModel.pushBits (encOf γ hse) count bits).2.length ≤ 1 ∧
      (EncoderModel.pushBits (encOf γ hse) count bits).1 =
        exWB (encOf γ hse) (EncoderModel.pushBits (encOf γ hse) count bits).1.currentByte
          (EncoderModel.pushBits (encOf γ hse) count bits).1.bitIndex ∧
      EncWf (EncoderModel.pushBits (encOf γ hse) count bits).1 ∧
      EncoderBlock (withMemory γ (emitBytes (memory γ) buf os
        (EncoderModel.pushBits (encOf γ hse) count bits).2)) hse := by
  obtain ⟨-, hps, -, he1, wf1⟩ := pushBits_spec wf hcnt hbits
  refine ⟨?_, hps, he1, wf1, ex_encBlock_withMemory blk (ex_emitBytes_length _ _ _ _)⟩
  rw [h, ex_final_emit blk ⟨wf1.1, wf1.2.1⟩ hoa hc0 (by omega)]

/-- `can_take_byte`'s answer as a strict bound, the counter below 2^64. -/
theorem ex_ult_iff {c b : Int} (hc0 : 0 ≤ c) (hcb : c ≤ b) (hb : b < 18446744073709551616) :
    BV.relation 64 .ult c b = true ↔ c < b := by
  rw [bvR_ult, decide_eq_true_eq, Int.emod_eq_of_lt hc0 (by simp; omega),
    Int.emod_eq_of_lt (by omega) (by simp; omega)]

theorem encoderStYieldTagBit_wp :
    ProcWp CT EncoderStYieldTagBit.contract PT "encoder_st_yield_tag_bit" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderStYieldTagBit.contract, ReturnSpec.toContract, EncoderStYieldTagBit.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hse buf bufSize os
    obtain ⟨⟨blk, wf⟩, hoa, hc0, hcle⟩ := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    obtain ⟨-, -, -, ho0, hofit, hbs, -, -, -⟩ := ex_oa hoa
    have b2 : (hse + 2).toNat < (memory γ).length := by omega
    have b4 : (hse + 4).toNat < (memory γ).length := by omega
    have b5 : (hse + 5).toNat < (memory γ).length := by omega
    obtain ⟨hlm, -, -, -, h2, -⟩ := enc_fields hg0 blk hl
    clear hl0 fit
    simp only [memory] at b2 b4 b5
    simp only [encoder_st_yield_tag_bit, encoder_st_yield_tag_bitBody]
    wp_call
    case pre =>
      simp only [EncoderCanTakeByte.spec, calleeEntry_def]
      exact ⟨ho0, by omega, by simpa using hofit⟩
    case post =>
      intro v γ' h
      simp only [EncoderCanTakeByte.spec, updLocal_glob, calleeEntry_def] at h
      obtain ⟨rfl, hγ⟩ := h
      subst γ'
      by_cases hult : BV.relation 64 .ult (cell γ os) bufSize = true
      · have hlt : cell γ os < bufSize := (ex_ult_iff hc0 hcle hbs).1 hult
        rw [if_pos hult]
        wp_if hok
        · wp_if hml
          · simp only [h2] at hml
            wp_call
            case pre =>
              simp only [EncoderAddTagBit.spec, calleeEntry_def]
              exact ⟨⟨blk, wf⟩, hoa, hc0, hlt⟩
            case post =>
              intro γ' h
              simp only [EncoderAddTagBit.spec, updLocal_glob, calleeEntry_def] at h
              refine WpD.retv (v := 4) rfl ?_
              simp only [returning_post_ret_some, EncoderModel.stYieldTagBit, hult, ↓reduceIte,
                hml.2]
              exact ⟨by trivial, h⟩
          · simp only [h2] at hml
            have hml' : (encOf γ hse).matchLength ≠ 0 := by omega
            wp_call
            case pre =>
              simp only [EncoderAddTagBit.spec, calleeEntry_def]
              exact ⟨⟨blk, wf⟩, hoa, hc0, hlt⟩
            case post =>
              intro γ' h
              simp only [EncoderAddTagBit.spec, updLocal_glob, calleeEntry_def] at h
              obtain ⟨hγ', hps, he1, wf1, blkG⟩ :=
                ex_after_push blk wf hoa hc0 hlt ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ h
              simp only [EncoderModel.stYieldTagBit, hult, ↓reduceIte, hml', BACKREF_MARKER]
              generalize hP : EncoderModel.pushBits (encOf γ hse) 1 0 = P at hγ' hps he1 wf1 blkG ⊢
              obtain ⟨e1, ps⟩ := P
              simp only at hγ' hps he1 wf1 blkG ⊢
              have hl1 : e1.index.length = 512 ∧ e1.buffer.length = 512 := ⟨wf1.1, wf1.2.1⟩
              obtain ⟨hlm1, -, -, -, -, h31, -⟩ := enc_fields hγ' blkG hl1
              rw [memory_withMemory, ex_emitBytes_length] at hlm1
              refine store_seq_g (i := hse + 4) (v := BV.binaryTotal 16 .sub e1.matchPos 1)
                (by wp_eval) (by wp_eval [h31, hlm1, bvT_sub]; omega) (by omega) (by rw [hlm1]; exact b4)
                (enc_st (e' := { e1 with outgoingBits := (BV.binaryTotal 16 .sub e1.matchPos 1) })
                  hγ' blkG hl1 4 (by decide) (by simp) (enc_set_4 e1 _)) ?_
              have hl2 : ({ e1 with outgoingBits := (BV.binaryTotal 16 .sub e1.matchPos 1) }).index.length
                  = 512 ∧ ({ e1 with outgoingBits := (BV.binaryTotal 16 .sub e1.matchPos 1) }).buffer.length = 512 := hl1
              generalize he2 : { e1 with outgoingBits := (BV.binaryTotal 16 .sub e1.matchPos 1) } = e2 at hl2 ⊢
              refine store_seq_g (i := hse + 5) (v := 8)
                (g' := putEnc (withMemory γ (emitBytes (memory γ) buf os ps)) hse { e2 with outgoingBitsCount := 8 })
                ?hi5 ?hv5 (by omega) ?hb5 ?hg5 ?_
              case hg5 => exact enc_st rfl blkG hl2 5 (by decide) (by simp) (enc_set_5 _ _)
              case hi5 => wp_eval
              case hv5 => wp_eval
              case hb5 =>
                show _ < ((putEnc _ hse _).arrs "mem").length
                rw [enc_len rfl blkG hl2, memory_withMemory, ex_emitBytes_length]; exact b5
              refine WpD.retv (v := 5) rfl ?_
              simp only [returning_post_ret_some, EncoderModel.stYieldTagBit, hult, ↓reduceIte,
                hml', BACKREF_MARKER, hP]
              refine ⟨by trivial, ?_⟩
              subst he2
              have := ex_final_emit (e := { e1 with outgoingBits := (BV.binaryTotal 16 .sub e1.matchPos 1), outgoingBitsCount := 8 }) (p := ps) blk hl1 hoa hc0 (by omega)
              exact this
          · exact ⟨by omega, b2⟩
      · rw [if_neg hult]
        wp_if hok
        refine WpD.retv (v := 3) rfl ?_
        simp only [returning_post_ret_some, EncoderModel.stYieldTagBit, hult]
        refine ⟨by trivial, ?_⟩
        show γ = withMemory γ (putEncMem (memory γ) hse (encOf γ hse))
        rw [putEncMem_encOf blk, withMemory_self]
  · exact hpre.elim

end HS

theorem heatshrink_encoder_st_yield_tag_bit_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderStYieldTagBit.contract Heatshrink.Specs.library.table "encoder_st_yield_tag_bit" :=
  HS.encoderStYieldTagBit_wp
