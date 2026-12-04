set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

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

theorem decSize : Decoder.size = 296 := by decide

theorem dec_cells_length (d : Dec) : d.cells.length = 8 + d.input.length + d.window.length := by
  simp [Dec.cells]; omega

theorem decOf_lengths {state : Globals} {hsd : Int} (block : DecoderBlock state hsd) :
    (decOf state hsd).input.length = 32 ∧ (decOf state hsd).window.length = 256 ∧
      (decOf state hsd).cells = region state hsd Decoder.size := by
  rcases block with ⟨_, _, _, within⟩
  have sizeEq : Decoder.size.toNat = 296 := by decide
  have regionLength : (region state hsd Decoder.size).length = 296 := by
    simp only [region, List.length_take, List.length_drop]
    omega
  unfold decOf
  generalize region state hsd Decoder.size = cells at regionLength ⊢
  match cells, regionLength with
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, restLength =>
    simp only [List.length_cons] at restLength
    simp only [Dec.ofCells, Dec.cells, List.getD_cons_zero, List.getD_cons_succ,
      List.drop_succ_cons, List.drop_zero, List.length_take, List.length_drop,
      List.cons_append, List.nil_append]
    refine ⟨by omega, by omega, ?_⟩
    rw [List.take_of_length_le (l := rest.drop 32) (by simp; omega),
      List.take_append_drop]

theorem putDecMem_decOf {state : Globals} {hsd : Int} (block : DecoderBlock state hsd) :
    putDecMem (memory state) hsd (decOf state hsd) = memory state := by
  have cells_eq := (decOf_lengths block).2.2
  unfold putDecMem
  rw [cells_eq]
  exact writeBlock_region_self block.2

theorem putDec_decOf {state : Globals} {hsd : Int} (block : DecoderBlock state hsd) :
    putDec state hsd (decOf state hsd) = state := by
  unfold putDec; rw [putDecMem_decOf block, withMemory_self]

theorem dec_len {g γ : GlobalState} {hsd : Int} {d : Dec} (hg : g = putDec γ hsd d)
    (blk : DecoderBlock γ hsd) (hl : d.input.length = 32 ∧ d.window.length = 256) :
    (g.arrs "mem").length = (memory γ).length := by
  rw [mem_of_glob hg, putDecMem, writeBlock_length]
  rw [dec_cells_length, hl.1, hl.2]; have := blk.2.2.2; rw [decSize] at this; simpa using this

theorem dec_rd {g γ : GlobalState} {hsd : Int} {d : Dec} (hg : g = putDec γ hsd d)
    (blk : DecoderBlock γ hsd) (hl : d.input.length = 32 ∧ d.window.length = 256)
    (k : Nat) (hk : k < 296) :
    (g.arrs "mem")[(hsd + k).toNat]?.getD 0 = d.cells[k]?.getD 0 := by
  have fit := blk.2.2.2; rw [decSize] at fit
  rw [mem_of_glob hg, putDecMem, show (hsd + k).toNat = hsd.toNat + k by have := blk.2.1; omega]
  exact getD_writeBlock_inside (by rw [dec_cells_length, hl.1, hl.2]; simpa using fit)
    (by rw [dec_cells_length, hl.1, hl.2]; omega)

theorem dec_cell_0 (d : Dec) : d.cells[0]?.getD 0 = d.inputSize := by simp [Dec.cells]

theorem dec_cell_1 (d : Dec) : d.cells[1]?.getD 0 = d.inputIndex := by simp [Dec.cells]

theorem dec_cell_2 (d : Dec) : d.cells[2]?.getD 0 = d.outputCount := by simp [Dec.cells]

theorem dec_cell_3 (d : Dec) : d.cells[3]?.getD 0 = d.outputIndex := by simp [Dec.cells]

theorem dec_cell_4 (d : Dec) : d.cells[4]?.getD 0 = d.headIndex := by simp [Dec.cells]

theorem dec_cell_5 (d : Dec) : d.cells[5]?.getD 0 = d.state := by simp [Dec.cells]

theorem dec_cell_6 (d : Dec) : d.cells[6]?.getD 0 = d.currentByte := by simp [Dec.cells]

theorem dec_cell_7 (d : Dec) : d.cells[7]?.getD 0 = d.bitIndex := by simp [Dec.cells]

theorem dec_fields {g γ : GlobalState} {hsd : Int} {d : Dec} (hg : g = putDec γ hsd d)
    (blk : DecoderBlock γ hsd) (hl : d.input.length = 32 ∧ d.window.length = 256) :
    (g.arrs "mem").length = (memory γ).length ∧
    (g.arrs "mem")[(hsd + 0).toNat]?.getD 0 = d.inputSize ∧
    (g.arrs "mem")[hsd.toNat]?.getD 0 = d.inputSize ∧
    (g.arrs "mem")[(hsd + 1).toNat]?.getD 0 = d.inputIndex ∧
    (g.arrs "mem")[(hsd + 2).toNat]?.getD 0 = d.outputCount ∧
    (g.arrs "mem")[(hsd + 3).toNat]?.getD 0 = d.outputIndex ∧
    (g.arrs "mem")[(hsd + 4).toNat]?.getD 0 = d.headIndex ∧
    (g.arrs "mem")[(hsd + 5).toNat]?.getD 0 = d.state ∧
    (g.arrs "mem")[(hsd + 6).toNat]?.getD 0 = d.currentByte ∧
    (g.arrs "mem")[(hsd + 7).toNat]?.getD 0 = d.bitIndex := by
  have h0 := blk.2.1
  refine ⟨dec_len hg blk hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [dec_cell_0] using dec_rd hg blk hl 0 (by omega)
  · simpa [dec_cell_0] using dec_rd hg blk hl 0 (by omega)
  · simpa [dec_cell_1] using dec_rd hg blk hl 1 (by omega)
  · simpa [dec_cell_2] using dec_rd hg blk hl 2 (by omega)
  · simpa [dec_cell_3] using dec_rd hg blk hl 3 (by omega)
  · simpa [dec_cell_4] using dec_rd hg blk hl 4 (by omega)
  · simpa [dec_cell_5] using dec_rd hg blk hl 5 (by omega)
  · simpa [dec_cell_6] using dec_rd hg blk hl 6 (by omega)
  · simpa [dec_cell_7] using dec_rd hg blk hl 7 (by omega)

open DecoderModel in
theorem decoderFinish_wp : ProcWp CT DecoderFinish.contract PT "heatshrink_decoder_finish" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [DecoderFinish.contract, ReturnSpec.toContract, DecoderFinish.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hsd
    have blk := hpre
    have hl0 : (decOf γ hsd).input.length = 32 ∧ (decOf γ hsd).window.length = 256 :=
      ⟨(decOf_lengths blk).1, (decOf_lengths blk).2.1⟩
    have hg0 : γ = putDec γ hsd (decOf γ hsd) := (putDec_decOf blk).symm
    have h0 := blk.2.1
    have hfit : hsd.toNat + 296 ≤ (memory γ).length := by
      have := blk.2.2.2; rw [decSize] at this; simpa using this
    obtain ⟨hL, hf0, hf0', hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := dec_fields hg0 blk hl0
    simp only [heatshrink_decoder_finish, heatshrink_decoder_finishBody]
    have h1 := blk.1
    wp_vc
    refine ⟨fun h => by omega, fun _ => ?_⟩
    simp only [hf0, hf0', hf5, hL, finish, Decoder.TAG_BIT, Decoder.BACKREF_INDEX_LSB,
      Decoder.BACKREF_INDEX_MSB, Decoder.BACKREF_COUNT_LSB, Decoder.BACKREF_COUNT_MSB,
      Decoder.YIELD_LITERAL, Decoder.FINISH_DONE, Decoder.FINISH_MORE]
    refine ⟨⟨by omega, by omega⟩, fun h => ⟨⟨by omega, by omega⟩, fun h2 => ?_, fun h2 => ?_⟩, fun h => ?_⟩
    all_goals (by_cases hA : (decOf γ hsd).state = 0 ∨ (decOf γ hsd).state = 3 ∨
        (decOf γ hsd).state = 2 ∨ (decOf γ hsd).state = 5 ∨ (decOf γ hsd).state = 4 ∨
        (decOf γ hsd).state = 1 <;> by_cases hB : (decOf γ hsd).inputSize = 0 <;>
      simp only [hA, hB, ite_true, ite_false, if_true, if_false] <;> omega)
  · exact hpre.elim

end HS

theorem heatshrink_heatshrink_decoder_finish_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.DecoderFinish.contract Heatshrink.Specs.library.table "heatshrink_decoder_finish" :=
  HS.decoderFinish_wp
