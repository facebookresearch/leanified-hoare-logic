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

theorem bvN_def (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal

theorem memory_withMemory (state : Globals) (c : List Int) : memory (withMemory state c) = c := by
  simp [memory, withMemory, Globals.putArr, upd]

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

theorem enc_cell_buffer (e : Enc) (hi : e.index.length = 512) (j : Nat) :
    e.cells[523 + j]?.getD 0 = e.buffer[j]?.getD 0 := by
  simp only [Enc.cells, List.append_assoc]
  rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega),
    List.getElem?_append_right (by simp only [List.length_cons, List.length_nil, hi]; omega)]
  simp only [List.length_cons, List.length_nil, hi]
  rw [show 523 + j - (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) - 512 = j by omega]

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

theorem enc_rd_buffer {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    {j : Int} (hj0 : 0 ≤ j) (hj : j < 512) :
    (g.arrs "mem")[(hse + 523 + j).toNat]?.getD 0 = e.buffer[j.toNat]?.getD 0 := by
  have := enc_rd hg blk hl (523 + j.toNat) (by omega)
  rw [show hse + ((523 + j.toNat : Nat) : Int) = hse + 523 + j by omega,
    enc_cell_buffer e hl.1 j.toNat] at this
  exact this

theorem encoderPushLiteralByte_wp :
    ProcWp CT EncoderPushLiteralByte.contract PT "encoder_push_literal_byte" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderPushLiteralByte.contract, VoidSpec.toContract, EncoderPushLiteralByte.spec,
    void_pre] at hpre ⊢
  split at hpre
  · rename_i hse buf bufSize os
    have hready := hpre
    obtain ⟨⟨blk, wf⟩, hoa, hc0, hclt⟩ := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    obtain ⟨hlm, -, -, hmsi, -⟩ := enc_fields hg0 blk hl
    obtain ⟨-, -, -, -, hin, hm0, hml0, -, hmsiI, -⟩ := wf
    have hml := hl0
    clear hl0
    simp only [encoder_push_literal_byte, encoder_push_literal_byteBody]
    wp_step [hmsi, hlm]
    wp_call
    case pre => simp [EncoderGetInputOffset.spec]
    case post =>
      intro v γ' h
      simp only [EncoderGetInputOffset.spec, calleeEntry_def] at h
      obtain ⟨rfl, hγ⟩ := h
      subst γ'
      have hoff : (256 + ((encOf γ hse).matchScanIndex - 1) % 65536) % 65536 =
          BV.binaryTotal 16 .add 256 (BV.binaryTotal 16 .sub (encOf γ hse).matchScanIndex 1) := by
        rw [bvT_add, bvT_sub]; rfl
      have hoffr : 255 ≤ BV.binaryTotal 16 .add 256 (BV.binaryTotal 16 .sub (encOf γ hse).matchScanIndex 1) ∧
          BV.binaryTotal 16 .add 256 (BV.binaryTotal 16 .sub (encOf γ hse).matchScanIndex 1) ≤ 511 := by
        rw [bvT_add, bvT_sub]; simp only [Int.reducePow]; omega
      have hrd := enc_rd_buffer hg0 blk hl (j := BV.binaryTotal 16 .add 256
        (BV.binaryTotal 16 .sub (encOf γ hse).matchScanIndex 1)) (by omega) (by omega)
      refine WpD.lassign_seq (v := BV.binaryTotal 16 .add 256 (BV.binaryTotal 16 .sub (encOf γ hse).matchScanIndex 1)) ?_ ?_
      · wp_eval; exact hoff
      refine WpD.lassign_seq (v := (encOf γ hse).buffer[(BV.binaryTotal 16 .add 256
        (BV.binaryTotal 16 .sub (encOf γ hse).matchScanIndex 1)).toNat]?.getD 0 % 256) ?_ ?_
      · wp_eval [hrd, hlm]; omega
      wp_call
      case pre =>
        simp only [EncoderPushBits.spec, calleeEntry_def]
        exact ⟨hready, by decide, by decide⟩
      case post =>
        intro γ' h
        simp only [EncoderPushBits.spec] at h
        simp only [void_post_ok, EncoderModel.pushLiteralByte, bvN_def, List.getD_eq_getElem?_getD,
          Int.reducePow]
        exact h
  · exact hpre.elim

end HS

theorem heatshrink_encoder_push_literal_byte_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderPushLiteralByte.contract Heatshrink.Specs.library.table "encoder_push_literal_byte" :=
  HS.encoderPushLiteralByte_wp
