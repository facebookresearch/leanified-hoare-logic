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

theorem writeBlock_snoc {m l : List Int} {s : Int} {v : Int}
    (fit : s.toNat + l.length + 1 ≤ m.length) :
    (writeBlock m s l).set (s.toNat + l.length) v = writeBlock m s (l ++ [v]) := by
  apply List.ext_getElem?
  intro k
  have prefixLength : min s.toNat m.length = s.toNat := by omega
  simp only [writeBlock, List.getElem?_set, List.getElem?_append, List.length_append,
    List.length_take, List.getElem?_take, List.getElem?_drop, List.length_drop,
    prefixLength, List.length_cons, List.length_nil, List.getElem?_cons, List.getElem?_nil]
  repeat' split
  all_goals first | rfl | omega | (congr 2; omega) | simp_all | skip
  all_goals omega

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

theorem store_seq_g {F : ProcTable} {Γ : Contracts} {σ : State} {idx val : Expr} {c : Cmd}
    {Q : Exit → Prop} {i v : Int} {g' : GlobalState}
    (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v) (h0 : 0 ≤ i)
    (hlt : i.toNat < (σ.glob.arrs "mem").length)
    (hg' : ({ vars := σ.glob.vars, arrs := upd σ.glob.arrs "mem" ((σ.glob.arrs "mem").set i.toNat v) } :
      GlobalState) = g')
    (k : WpD F Γ c Q ⟨g', σ.loc⟩) : WpD F Γ (.seq (.store "mem" idx val) c) Q σ := by
  refine WpD.store_seq hi hv h0 hlt ?_
  rw [updArr_def, hg']; exact k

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

/-- `last[byte]` once the first `count` positions are indexed. -/
def exLastSeen (buffer : List Int) (count : Nat) (byte : Int) : Int :=
  match (List.range count).reverse.find? (fun j => BV.norm 8 (buffer.getD j 0) = byte) with
  | some j => Int.ofNat j
  | none => 0xFFFF

theorem exLastSeen_succ {buffer : List Int} {count : Nat} {byte : Int} :
    exLastSeen buffer (count + 1) byte =
      if BV.norm 8 (buffer.getD count 0) = byte then (count : Int)
      else exLastSeen buffer count byte := by
  unfold exLastSeen
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.find?_cons]
  by_cases same : BV.norm 8 (buffer.getD count 0) = byte <;>
    simp only [same, decide_true, decide_false, if_true, if_false, Int.ofNat_eq_natCast]

theorem ex_prevOccurrence_eq {buffer : List Int} {position : Nat} :
    EncoderModel.prevOccurrence buffer position =
      exLastSeen buffer position (BV.norm 8 (buffer.getD position 0)) := rfl

theorem exLastSeen_bounds {buffer : List Int} {count : Nat} {byte : Int} :
    0 ≤ exLastSeen buffer count byte ∧
      (exLastSeen buffer count byte < count ∨ exLastSeen buffer count byte = 0xFFFF) := by
  unfold exLastSeen
  split
  · next j found =>
    have := List.mem_of_find?_eq_some found
    simp at this
    simp only [Int.ofNat_eq_natCast]
    omega
  · exact ⟨by decide, .inr rfl⟩

theorem ex_restore_top (γ : GlobalState) (x : GVar) (v : Int) (M : List Int) :
    ({ vars := upd (withMemory (Globals.setVar γ x v) M).vars x (γ.vars x),
       arrs := (withMemory (Globals.setVar γ x v) M).arrs } : GlobalState) = withMemory γ M := by
  cases γ
  simp only [withMemory, Globals.putArr, Globals.setVar, GlobalState.mk.injEq, and_true]
  funext y
  simp only [upd]
  split <;> simp_all

theorem ex_cells_index (e : Enc) {newIndex : List Int} (oldLength : e.index.length = 512)
    (newLength : newIndex.length = 512) (offset : Nat) :
    ({ e with index := newIndex } : Enc).cells[offset]?.getD 0 =
      if 11 ≤ offset ∧ offset < 523 then newIndex[offset - 11]?.getD 0
      else e.cells[offset]?.getD 0 := by
  simp only [Enc.cells]
  by_cases front : offset < 11
  · rw [if_neg (by omega), List.append_assoc, List.append_assoc,
      List.getElem?_append_left (by simpa using front),
      List.getElem?_append_left (by simpa using front)]
  by_cases middle : offset < 523
  · rw [if_pos ⟨by omega, middle⟩, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp
  · rw [if_neg (by omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp [newLength, oldLength]

theorem ex_doIndexing_target {γ : GlobalState} {hse : Int} (blk : EncoderBlock γ hse)
    (hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512)
    (nonneg : 0 ≤ (encOf γ hse).inputSize) (below : (encOf γ hse).inputSize ≤ 256) (a : Nat) :
    (putEncMem (memory γ) hse (EncoderModel.doIndexing (encOf γ hse)))[a]?.getD 0 =
      if hse.toNat + 11 ≤ a ∧ a < hse.toNat + 11 + (256 + (encOf γ hse).inputSize).toNat then
        EncoderModel.prevOccurrence (encOf γ hse).buffer (a - hse.toNat - 11)
      else (memory γ)[a]?.getD 0 := by
  have fit := blk.2.2.2; rw [encSize] at fit
  have h1 := blk.1
  have hm := putEncMem_encOf blk
  have cells : ∀ offset : Nat, offset < 1035 →
      (encOf γ hse).cells[offset]?.getD 0 = (memory γ)[hse.toNat + offset]?.getD 0 := by
    intro offset ho
    rw [← hm, putEncMem, getD_writeBlock_inside (by rw [enc_cells_length, hl.1, hl.2]; simpa using fit)
      (by rw [enc_cells_length, hl.1, hl.2]; omega)]
  have hend : BV.binaryTotal 16 .add 256 (encOf γ hse).inputSize = 256 + (encOf γ hse).inputSize := by
    rw [bvT_add]; simp only [Int.reducePow]; omega
  simp only [EncoderModel.doIndexing, hend]
  obtain ⟨indexLength, bufferLength⟩ := hl
  generalize encOf γ hse = e at indexLength bufferLength nonneg below cells ⊢
  generalize countEq : (256 + e.inputSize).toNat = count
  have countBelow : count ≤ 512 := by omega
  generalize entriesEq : (List.range count).map (EncoderModel.prevOccurrence e.buffer) = entries
  have entriesLength : entries.length = count := by rw [← entriesEq]; simp
  have indexFits : (0 : Int).toNat + entries.length ≤ e.index.length := by
    rw [entriesLength, indexLength]; simpa using countBelow
  have newLength : (writeBlock e.index 0 entries).length = 512 := by
    rw [writeBlock_length indexFits, indexLength]
  unfold putEncMem
  by_cases inBlock : hse.toNat ≤ a ∧ a < hse.toNat + 1035
  · obtain ⟨offset, rfl⟩ : ∃ offset, a = hse.toNat + offset := ⟨a - hse.toNat, by omega⟩
    rw [getD_writeBlock_inside (by rw [enc_cells_length, newLength, bufferLength]; simpa using fit)
        (by rw [enc_cells_length, newLength, bufferLength]; omega),
      ex_cells_index e indexLength newLength, ← cells offset (by omega)]
    by_cases entry : 11 ≤ offset ∧ offset < 11 + count
    · rw [if_pos ⟨entry.1, by omega⟩, if_pos ⟨by omega, by omega⟩]
      have inside := getD_writeBlock_inside (offset := offset - 11) indexFits (by omega)
      simp only [Int.toNat_zero, Nat.zero_add] at inside
      rw [inside, ← entriesEq, show hse.toNat + offset - hse.toNat - 11 = offset - 11 by omega]
      simp only [List.getElem?_map, List.getElem?_range (show offset - 11 < count by omega),
        Option.map_some, Option.getD_some]
    · rw [if_neg (show ¬(hse.toNat + 11 ≤ hse.toNat + offset ∧
          hse.toNat + offset < hse.toNat + 11 + count) by omega)]
      by_cases index : 11 ≤ offset ∧ offset < 523
      · rw [if_pos index]
        have outside := getD_writeBlock_outside (address := offset - 11) indexFits
          (by simp only [Int.toNat_zero, entriesLength]; omega)
        rw [outside]
        have same := ex_cells_index e indexLength indexLength offset
        rw [if_pos index] at same
        exact same.symm
      · rw [if_neg index]
  · rw [getD_writeBlock_outside (by rw [enc_cells_length, newLength, bufferLength]; simpa using fit)
      (by rw [enc_cells_length, newLength, bufferLength]; omega), if_neg (by omega)]

theorem ex_doIndexing_length {γ : GlobalState} {hse : Int} (blk : EncoderBlock γ hse)
    (hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512)
    (nonneg : 0 ≤ (encOf γ hse).inputSize) (below : (encOf γ hse).inputSize ≤ 256) :
    (putEncMem (memory γ) hse (EncoderModel.doIndexing (encOf γ hse))).length = (memory γ).length := by
  have fit := blk.2.2.2; rw [encSize] at fit
  have hend : BV.binaryTotal 16 .add 256 (encOf γ hse).inputSize = 256 + (encOf γ hse).inputSize := by
    rw [bvT_add]; simp only [Int.reducePow]; omega
  simp only [EncoderModel.doIndexing, hend, putEncMem]
  rw [writeBlock_length]
  rw [enc_cells_length]
  show _ + (11 + (writeBlock _ _ _).length + _) ≤ _
  rw [writeBlock_length (by simp [hl.1]; omega), hl.1, hl.2]; simpa using fit

theorem ex_getD_set (l : List Int) (i j : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[j]?.getD 0 = if i = j then v else l[j]?.getD 0 := by
  rw [List.getElem?_set]; split <;> simp_all

theorem encoderDoIndexing_wp :
    ProcWp CT EncoderDoIndexing.contract PT "encoder_do_indexing" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderDoIndexing.contract, VoidSpec.toContract, EncoderDoIndexing.spec,
    void_pre] at hpre ⊢
  split at hpre
  · rename_i hse
    obtain ⟨⟨blk, wf⟩, ⟨hcap, htop0, htop⟩, hbt⟩ := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    rw [encSize] at hbt
    obtain ⟨hlm, h0f, -⟩ := enc_fields hg0 blk hl
    obtain ⟨-, -, hbs, hin0, hin, -⟩ := wf
    clear hl0
    simp only [encoder_do_indexing, encoder_do_indexingBody]
    refine WpD.lassign_seq (v := γ.vars "heap_top") (by wp_eval) ?_
    wp_call
    case pre => simp [ArenaAlloc.spec]
    case post =>
      intro v γ' h
      simp only [ArenaAlloc.spec, calleeEntry_def, updLocal_glob] at h
      rw [if_neg (by omega)] at h
      obtain ⟨rfl, rfl⟩ := h
      wp_if hneg
      · exfalso; omega
      refine WpD.skip_seq ?_
      refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
      have hcap' : γ.vars "mem_cap" = ((memory γ).length : Int) := hcap
      have hfit1 : (γ.vars "heap_top").toNat + 256 ≤ (memory γ).length := by omega
      wp_while_framed (fun τ => 0 ≤ τ.loc "j" ∧ τ.loc "j" ≤ 256 ∧
        τ.glob = withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 256))
          (writeBlock (memory γ) (γ.vars "heap_top") (List.replicate (τ.loc "j").toNat 65535)))
      case init =>
        wp_eval
        simp only [List.replicate_zero, writeBlock, List.append_nil, List.length_nil, Nat.add_zero,
          List.take_append_drop]
        exact (withMemory_self _).symm
      case guard => intro τ _ _; exact ⟨_, rfl⟩
      case body =>
        intro τ ⟨hj0, hj, hg⟩ hA hb
        have hlast : τ.loc "last" = γ.vars "heap_top" := by
          have := hA.loc "last" rfl; wp_eval at this; exact this
        have hm := mem_of_glob hg
        have hlenm : (τ.glob.arrs "mem").length = (memory γ).length := by
          rw [hm, writeBlock_length]; simp; omega
        wp_eval at hb
        refine WpD.store_seq (i := γ.vars "heap_top" + τ.loc "j") (v := 65535) (by wp_eval [hlast])
          (by wp_eval) (by omega) (by rw [hlenm]; omega) ?_
        refine WpD.lassign (v := τ.loc "j" + 1) (by wp_eval) ?_
        wp_eval
        refine ⟨by omega, by omega, ?_⟩
        apply glob_put hg |>.trans
        rw [hm, show (γ.vars "heap_top" + τ.loc "j").toNat = (γ.vars "heap_top").toNat +
            (List.replicate (τ.loc "j").toNat (65535 : Int)).length by simp; omega,
          writeBlock_snoc (by simp; omega), ← List.replicate_succ']
        congr 3; omega
      case exit =>
        intro τ ⟨hj0, hj, hg⟩ hA hb
        have hlast : τ.loc "last" = γ.vars "heap_top" := by
          have := hA.loc "last" rfl; wp_eval at this; exact this
        have hmark : τ.loc "mark" = γ.vars "heap_top" := by
          have := hA.loc "mark" rfl; wp_eval at this; exact this
        have hhse : τ.loc "hse" = hse := by
          have := hA.loc "hse" rfl; wp_eval at this; exact this
        wp_eval at hb
        have hj256 : τ.loc "j" = 256 := by omega
        rw [hj256] at hg
        clear hA hb hj0 hj hj256
        rw [show Int.toNat 256 = 256 from rfl] at hg
        generalize hM1 : writeBlock (memory γ) (γ.vars "heap_top") (List.replicate 256 65535) = M1 at hg
        have hM1l : M1.length = (memory γ).length := by
          rw [← hM1, writeBlock_length]; rw [List.length_replicate]; omega
        have hM1o : ∀ a : Nat, (a : Int) < γ.vars "heap_top" → M1[a]?.getD 0 = (memory γ)[a]?.getD 0 := by
          intro a ha
          rw [← hM1]
          exact getD_writeBlock_outside (by rw [List.length_replicate]; omega) (by omega)
        have hM1t : ∀ b : Nat, b < 256 → M1[(γ.vars "heap_top").toNat + b]?.getD 0 = 65535 := by
          intro b hb
          rw [← hM1, getD_writeBlock_inside (by rw [List.length_replicate]; omega)
            (by rw [List.length_replicate]; omega), List.getElem?_replicate, if_pos hb]
          rfl
        clear hM1
        have hm := mem_of_glob hg
        wp_call
        case pre => simp [EncoderGetInputOffset.spec]
        case post =>
          intro v γ' h
          simp only [EncoderGetInputOffset.spec, calleeEntry_def] at h
          obtain ⟨rfl, hγ⟩ := h
          subst γ'
          have hh0 : (M1)[(hse + 0).toNat]?.getD 0 = (encOf γ hse).inputSize := by
            rw [hM1o _ (by omega), ← h0f]; rfl
          refine WpD.lassign_seq (v := 256 + (encOf γ hse).inputSize)
            (by wp_eval [hhse, hm, hh0]; refine ⟨⟨by omega, ?_⟩, by omega⟩; rw [hM1l]; omega) ?_
          refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
          wp_while_framed (fun τ => ∃ (i : Nat) (M : List Int), τ.loc "i" = i ∧
            (i : Int) ≤ 256 + (encOf γ hse).inputSize ∧
            τ.glob = withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 256)) M ∧
            M.length = (memory γ).length ∧
            (∀ a : Nat, (a : Int) < γ.vars "heap_top" → (a < hse.toNat + 11 ∨ hse.toNat + 11 + i ≤ a) →
              M[a]?.getD 0 = (memory γ)[a]?.getD 0) ∧
            (∀ k : Nat, k < i → M[hse.toNat + 11 + k]?.getD 0 =
              EncoderModel.prevOccurrence (encOf γ hse).buffer k) ∧
            (∀ b : Nat, b < 256 → M[(γ.vars "heap_top").toNat + b]?.getD 0 =
              exLastSeen (encOf γ hse).buffer i b))
          case init =>
            refine ⟨0, M1, by wp_eval; rfl, by omega, by wp_eval [hg], hM1l, fun a ha _ => hM1o a ha,
              fun k hk => absurd hk (Nat.not_lt_zero _), fun b hb => ?_⟩
            rw [hM1t b hb]; rfl
          case guard => intro τ _ _; exact ⟨_, rfl⟩
          case body =>
            intro τ ⟨i, M, hi, hiE, hgM, hMl, hout, hidx, hls⟩ hA hb
            have hlast2 : τ.loc "last" = γ.vars "heap_top" := by
              have := hA.loc "last" rfl; wp_eval [hlast] at this; exact this
            have hhse2 : τ.loc "hse" = hse := by
              have := hA.loc "hse" rfl; wp_eval [hhse] at this; exact this
            have hend : τ.loc "end" = 256 + (encOf γ hse).inputSize := by
              have := hA.loc "end" rfl; wp_eval at this; exact this
            wp_eval [hi, hend] at hb
            have hilt : (i : Int) < 256 + (encOf γ hse).inputSize := by omega
            have hmM := mem_of_glob hgM
            have hrd : M[(hse + 523 + (i : Int)).toNat]?.getD 0 = (encOf γ hse).buffer[i]?.getD 0 := by
              rw [show (hse + 523 + (i : Int)).toNat = hse.toNat + 523 + i by omega,
                hout _ (by omega) (.inr (by omega))]
              have := enc_rd hg0 blk hl (523 + i) (by omega)
              rw [enc_cell_buffer _ hl.1, show (hse + ((523 + i : Nat) : Int)).toNat = hse.toNat + 523 + i by omega] at this
              exact this
            clear hA
            generalize hbyte : BV.norm 8 ((encOf γ hse).buffer.getD i 0) = byte
            have hb0 : 0 ≤ byte ∧ byte < 256 := by rw [← hbyte, bvN_def]; omega
            generalize hprev : exLastSeen (encOf γ hse).buffer i byte = prev
            have hpv : 0 ≤ prev ∧ prev < 65536 := by
              have := hprev ▸ (exLastSeen_bounds (buffer := (encOf γ hse).buffer) (count := i) (byte := byte))
              omega
            have hlv : M[(γ.vars "heap_top" + byte).toNat]?.getD 0 = prev := by
              have := hls byte.toNat (by omega)
              rw [show (γ.vars "heap_top" + byte).toNat = (γ.vars "heap_top").toNat + byte.toNat by omega, this,
                Int.toNat_of_nonneg hb0.1, hprev]
            refine WpD.lassign_seq (v := byte) (by
              wp_eval [hhse2, hi, hmM, hrd]
              refine ⟨⟨by omega, by rw [hMl]; omega⟩, ?_⟩
              rw [← hbyte, bvN_def, List.getD_eq_getElem?_getD]; rfl) ?_
            refine WpD.lassign_seq (v := prev) (by
              wp_eval [hlast2, hmM, hlv]
              exact ⟨by omega, by rw [hMl]; omega⟩) ?_
            have ha1 : (hse + 11 + (i : Int)).toNat = hse.toNat + 11 + i := by omega
            have ha2 : (γ.vars "heap_top" + byte).toNat = (γ.vars "heap_top").toNat + byte.toNat := by omega
            refine store_seq_g (i := hse + 11 + i) (v := prev)
              (g' := withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 256))
                (M.set (hse + 11 + (i : Int)).toNat prev)) (by wp_eval [hhse2, hi])
              (by wp_eval; omega) (by omega)
              (by show (hse + 11 + (i : Int)).toNat < (τ.glob.arrs "mem").length; rw [hmM, hMl]; omega)
              (by rw [← hmM]; exact glob_put hgM) ?_
            refine store_seq_g (i := γ.vars "heap_top" + byte) (v := i)
              (g' := withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 256))
                ((M.set (hse + 11 + (i : Int)).toNat prev).set (γ.vars "heap_top" + byte).toNat i))
              (by wp_eval [hlast2]) (by wp_eval [hi]; omega) (by omega)
              (by rw [mem_of_glob rfl, List.length_set, hMl]; omega) (glob_put rfl) ?_
            refine WpD.lassign (v := (i : Int) + 1) (by wp_eval [hi]; omega) ?_
            refine ⟨i + 1, (M.set (hse + 11 + (i : Int)).toNat prev).set (γ.vars "heap_top" + byte).toNat i,
              by wp_eval; omega, by omega, rfl, by simp only [List.length_set, hMl], ?_, ?_, ?_⟩
            · intro a ha hout'
              rw [ex_getD_set _ _ _ _ (by simp only [List.length_set, hMl]; omega),
                ex_getD_set _ _ _ _ (by rw [hMl]; omega), if_neg (by omega), if_neg (by omega)]
              exact hout a ha (by omega)
            · intro k hk
              rw [ex_getD_set _ _ _ _ (by simp only [List.length_set, hMl]; omega),
                ex_getD_set _ _ _ _ (by rw [hMl]; omega), if_neg (by omega)]
              by_cases hki : k = i
              · subst hki
                rw [if_pos (by omega), ex_prevOccurrence_eq, hbyte, hprev]
              · rw [if_neg (by omega)]; exact hidx k (by omega)
            · intro b hb
              rw [ex_getD_set _ _ _ _ (by simp only [List.length_set, hMl]; omega),
                ex_getD_set _ _ _ _ (by rw [hMl]; omega),
                if_neg (show ¬ (hse + 11 + (i : Int)).toNat = (γ.vars "heap_top").toNat + b by omega),
                exLastSeen_succ, hbyte]
              by_cases hbb : byte = (b : Int)
              · rw [if_pos (show (γ.vars "heap_top" + byte).toNat = (γ.vars "heap_top").toNat + b by omega),
                  if_pos hbb]
              · rw [if_neg (show ¬ (γ.vars "heap_top" + byte).toNat = (γ.vars "heap_top").toNat + b by omega),
                  if_neg hbb]; exact hls b hb
          case exit =>
            intro τ ⟨i, M, hi, hiE, hgM, hMl, hout, hidx, hls⟩ hA hb
            have hmark2 : τ.loc "mark" = γ.vars "heap_top" := by
              have := hA.loc "mark" rfl; wp_eval [hmark] at this; exact this
            have hend : τ.loc "end" = 256 + (encOf γ hse).inputSize := by
              have := hA.loc "end" rfl; wp_eval at this; exact this
            wp_eval [hi, hend] at hb
            have hiE' : (i : Int) = 256 + (encOf γ hse).inputSize := by omega
            refine WpD.gassign (v := γ.vars "heap_top") (by wp_eval [hmark2]) ?_
            simp only [void_post_ok]
            refine ⟨M, ?_, ?_⟩
            · simp only [State.updGVar, hgM]
              exact ex_restore_top γ "heap_top" _ M
            · refine ⟨by rw [hMl, ex_doIndexing_length blk hl hin0 hin], fun a ha => ?_⟩
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                ex_doIndexing_target blk hl hin0 hin a]
              split
              · rename_i hin'
                obtain ⟨k, rfl⟩ : ∃ k, a = hse.toNat + 11 + k := ⟨a - hse.toNat - 11, by omega⟩
                rw [hidx k (by omega)]
                congr 1; omega
              · exact hout a ha (by omega)
  · exact hpre.elim

end HS

theorem heatshrink_encoder_do_indexing_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderDoIndexing.contract Heatshrink.Specs.library.table "encoder_do_indexing" :=
  HS.encoderDoIndexing_wp
