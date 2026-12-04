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

theorem bvT_and (w : Nat) (a b : Int) :
    BV.binaryTotal w .and a b = (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  simp [BV.binaryTotal, Lib.bvBinop_and]

theorem bvT_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp [BV.binaryTotal, Lib.bvBinop_or]

theorem bvT_shl (w : Nat) (a b : Int) :
    BV.binaryTotal w .shl a b = a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w := by
  simp [BV.binaryTotal, Lib.bvBinop_shl]

theorem bvT_lshr (w : Nat) (a b : Int) :
    BV.binaryTotal w .lshr a b = a % 2 ^ w / 2 ^ (b % 2 ^ w).toNat := by
  simp [BV.binaryTotal, Lib.bvBinop_lshr]

theorem bvN_def (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal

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

theorem store_g {F : ProcTable} {Γ : Contracts} {σ : State} {idx val : Expr}
    {Q : Exit → Prop} {i v : Int} {g' : GlobalState}
    (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v) (h0 : 0 ≤ i)
    (hlt : i.toNat < (σ.glob.arrs "mem").length)
    (hg' : ({ vars := σ.glob.vars, arrs := upd σ.glob.arrs "mem" ((σ.glob.arrs "mem").set i.toNat v) } :
      GlobalState) = g')
    (k : Q (.ok ⟨g', σ.loc⟩)) : WpD F Γ (.store "mem" idx val) Q σ := by
  refine WpD.store hi hv h0 hlt ?_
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

theorem enc_rd_out {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (a : Nat) (ha : a < hse.toNat ∨ hse.toNat + 1035 ≤ a) :
    (g.arrs "mem")[a]?.getD 0 = (memory γ)[a]?.getD 0 := by
  have fit := blk.2.2.2; rw [encSize] at fit
  rw [mem_of_glob hg, putEncMem]
  exact getD_writeBlock_outside (by rw [enc_cells_length, hl.1, hl.2]; simpa using fit)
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

theorem enc_st_out {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    {a : Nat} {v : Int} (ha : a < hse.toNat ∨ hse.toNat + 1035 ≤ a) :
    ({ vars := g.vars, arrs := upd g.arrs "mem" ((g.arrs "mem").set a v) } : GlobalState) =
      putEnc (withMemory γ ((memory γ).set a v)) hse e := by
  have fit := blk.2.2.2; rw [encSize] at fit
  have h1 := glob_put (X := (g.arrs "mem").set a v) hg
  rw [h1, putEnc, memory_withMemory, withMemory_withMemory, mem_of_glob hg, putEncMem, putEncMem,
    set_writeBlock (by rw [enc_cells_length, hl.1, hl.2]; simpa using fit)
      (by rw [enc_cells_length, hl.1, hl.2]; omega)]

theorem enc_set_8 (e : Enc) (v : Int) : { e with currentByte := v }.cells = e.cells.set 8 v := by
  simp [Enc.cells]

theorem enc_set_9 (e : Enc) (v : Int) : { e with bitIndex := v }.cells = e.cells.set 9 v := by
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

/-- `at = *output_size; *output_size = at + 1; buf[at] = value`, outside the
encoder block. -/
theorem ex_emit3 {F : ProcTable} {Γ : Contracts} {σ : State} {γ' : GlobalState} {hse : Int}
    {e : Enc} {valE : Expr} {Q : Exit → Prop} {os buf X Y : Int}
    (hg : σ.glob = putEnc γ' hse e) (blk : EncoderBlock γ' hse)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (hos : σ.loc "output_size" = os) (hbuf : σ.loc "buf" = buf)
    (ho0 : 0 ≤ os) (holt : os.toNat < (memory γ').length)
    (hoout : os.toNat < hse.toNat ∨ hse.toNat + 1035 ≤ os.toNat)
    (hp0 : 0 ≤ (memory γ')[os.toNat]?.getD 0)
    (hp1 : (memory γ')[os.toNat]?.getD 0 + 1 < 18446744073709551616)
    (hb0 : 0 ≤ buf + (memory γ')[os.toNat]?.getD 0)
    (hblt : (buf + (memory γ')[os.toNat]?.getD 0).toNat < (memory γ').length)
    (hbout : (buf + (memory γ')[os.toNat]?.getD 0).toNat < hse.toNat ∨
      hse.toNat + 1035 ≤ (buf + (memory γ')[os.toNat]?.getD 0).toNat)
    (hbne : (buf + (memory γ')[os.toNat]?.getD 0).toNat ≠ os.toNat)
    (hval : ∀ g : GlobalState, g = putEnc (withMemory γ' ((memory γ').set os.toNat
        ((memory γ')[os.toNat]?.getD 0 + 1))) hse e →
      evalExpr valE ⟨g, upd σ.loc "at" ((memory γ')[os.toNat]?.getD 0)⟩ = .ok X)
    (hXY : X = Y % 256)
    (k : Q (.ok ⟨putEnc (withMemory γ' (emitByte (memory γ') buf os Y)) hse e,
      upd σ.loc "at" ((memory γ')[os.toNat]?.getD 0)⟩)) :
    WpD F Γ ("at" ::= A "mem" (V "output_size") ;; "mem"⟦V "output_size"⟧ ::= BV.add 64 (V "at") 1 ;;
      "mem"⟦V "buf" + V "at"⟧ ::= valE) Q σ := by
  have fit := blk.2.2.2; rw [encSize] at fit
  have hlen := enc_len hg blk hl
  have hr := enc_rd_out hg blk hl _ hoout
  refine WpD.lassign_seq (v := (memory γ')[os.toNat]?.getD 0) ?_ ?_
  · wp_eval [hos]; rw [hlen, hr]; exact ⟨⟨ho0, holt⟩, rfl⟩
  have hpos1 : ((memory γ')[os.toNat]?.getD 0 + 1) % 18446744073709551616 =
      (memory γ')[os.toNat]?.getD 0 + 1 := Int.emod_eq_of_lt (by omega) hp1
  refine store_seq_g (i := os) (v := (memory γ')[os.toNat]?.getD 0 + 1) ?_ ?_ ho0
    (by show os.toNat < (σ.glob.arrs "mem").length; rw [hlen]; exact holt)
    (enc_st_out hg blk hl hoout) ?_
  · wp_eval [hos]
  · wp_eval; exact hpos1
  have blk1 : EncoderBlock (withMemory γ' ((memory γ').set os.toNat
      ((memory γ')[os.toNat]?.getD 0 + 1))) hse := ex_encBlock_withMemory blk (by simp)
  have hg1 := rfl (a := putEnc (withMemory γ' ((memory γ').set os.toNat
      ((memory γ')[os.toNat]?.getD 0 + 1))) hse e)
  have hlen1 := enc_len hg1 blk1 hl
  rw [memory_withMemory, List.length_set] at hlen1
  refine store_g (i := buf + (memory γ')[os.toNat]?.getD 0) (v := X) ?_ (hval _ rfl) hb0
    (by show _ < (List.length _); rw [hlen1]; exact hblt) (enc_st_out hg1 blk1 hl ?_) ?_
  · wp_eval [hbuf]
  · exact hbout
  · have heq : withMemory (withMemory γ' ((memory γ').set os.toNat
        ((memory γ')[os.toNat]?.getD 0 + 1))) ((memory (withMemory γ' ((memory γ').set os.toNat
        ((memory γ')[os.toNat]?.getD 0 + 1)))).set (buf + (memory γ')[os.toNat]?.getD 0).toNat X) =
        withMemory γ' (emitByte (memory γ') buf os Y) := by
      rw [withMemory_withMemory, memory_withMemory, emitByte]
      simp only [List.getD_eq_getElem?_getD, bvT_add, bvN_def, hXY]
      rw [show (2 : Int) ^ 64 = 18446744073709551616 by rfl, hpos1]; rfl
    rw [heq]; exact k

/-- A proposition `omega` does not look into. -/
def Hide (p : Prop) : Prop := p

/-- The encoder with its current byte and bit index replaced. -/
def exWB (e : Enc) (c b : Int) : Enc := { e with currentByte := c, bitIndex := b }

theorem exWB_c (e : Enc) (c b : Int) : (exWB e c b).currentByte = c := rfl

theorem exWB_b (e : Enc) (c b : Int) : (exWB e c b).bitIndex = b := rfl

theorem encoderPushBits_wp : ProcWp CT EncoderPushBits.contract PT "encoder_push_bits" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderPushBits.contract, VoidSpec.toContract, EncoderPushBits.spec, void_pre] at hpre ⊢
  split at hpre
  · rename_i hse count bits buf bufSize os
    obtain ⟨⟨⟨blk, wf⟩, hoa, hc0, hclt⟩, hk0, hk8⟩ := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    obtain ⟨hb0, hbs0, hbfit, ho0, hofit, hbs, d1, d2, d3⟩ := ex_oa hoa
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    obtain ⟨hlm, -, -, -, -, -, -, -, -, -, h8, h9⟩ := enc_fields hg0 blk hl
    simp only [cell, List.getD_eq_getElem?_getD] at hc0 hclt
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨s, hs8, hbi⟩, -, -⟩ := wf
    simp only [encoder_push_bits, encoder_push_bitsBody]
    have hguard' : ∀ (P : Prop), (count = 8 ∧ (0 ≤ hse + 9 ∧ (hse + 9).toNat < (γ.arrs "mem").length) ∧
        (γ.arrs "mem")[(hse + 9).toNat]?.getD 0 = 128 ↔ P) → (P ↔ count = 8 ∧ (encOf γ hse).bitIndex = 128) := by
      intro P hP; rw [← hP, h9]; constructor
      · rintro ⟨a, -, b⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; refine ⟨a, ⟨by omega, ?_⟩, b⟩; simp only [memory] at fit; omega
    wp_if hguard
    · have hg := (hguard' _ Iff.rfl).1 hguard
      have hpb : EncoderModel.pushBits (encOf γ hse) count bits = (encOf γ hse, [bits]) := by
        simp only [EncoderModel.pushBits, hg, and_self, ↓reduceIte]
      refine ex_emit3 (γ' := γ) (os := os) (buf := buf) (Y := bits) hg0 blk hl (by wp_eval) (by wp_eval)
        ho0 (by omega) (by omega) hc0 (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun g _ => by wp_eval) rfl ?_
      simp only [void_post_ok]
      rw [hpb]
      exact ex_final_emit (p := [bits]) blk hl hoa (by simpa [cell] using hc0)
        (by simp only [cell, List.getD_eq_getElem?_getD, List.length_singleton]; omega)
    · have hng : ¬ (count = 8 ∧ (encOf γ hse).bitIndex = 128) := by
        rintro ⟨a, b⟩
        rcases hguard with h | ⟨_, _, h⟩
        · exact h a
        · rw [h9] at h; exact h b
      have e1 : os.toNat < hse.toNat ∨ hse.toNat + 1035 ≤ os.toNat := by omega
      have e2 : (buf + (memory γ)[os.toNat]?.getD 0).toNat < hse.toNat ∨
          hse.toNat + 1035 ≤ (buf + (memory γ)[os.toNat]?.getD 0).toNat := by omega
      have e3 : (buf + (memory γ)[os.toNat]?.getD 0).toNat ≠ os.toNat := by omega
      have e4 : 0 ≤ buf + (memory γ)[os.toNat]?.getD 0 := by omega
      have e5 : (buf + (memory γ)[os.toNat]?.getD 0).toNat < (memory γ).length := by omega
      have e6 : (memory γ)[os.toNat]?.getD 0 + 1 < 18446744073709551616 := by omega
      have e7 : os.toNat < (memory γ).length := by omega
      have b8 : (hse + 8).toNat < (memory γ).length := by omega
      have b9 : (hse + 9).toNat < (memory γ).length := by omega
      have E : Hide ((os.toNat < hse.toNat ∨ hse.toNat + 1035 ≤ os.toNat) ∧
          ((buf + (memory γ)[os.toNat]?.getD 0).toNat < hse.toNat ∨
            hse.toNat + 1035 ≤ (buf + (memory γ)[os.toNat]?.getD 0).toNat) ∧
          (buf + (memory γ)[os.toNat]?.getD 0).toNat ≠ os.toNat ∧
          0 ≤ buf + (memory γ)[os.toNat]?.getD 0 ∧
          (buf + (memory γ)[os.toNat]?.getD 0).toNat < (memory γ).length ∧
          (memory γ)[os.toNat]?.getD 0 + 1 < 18446744073709551616 ∧
          os.toNat < (memory γ).length) := ⟨e1, e2, e3, e4, e5, e6, e7⟩
      clear e1 e2 e3 e4 e5 e6 e7 fit hguard hguard' d1 d2 d3 hbfit hbs hofit hbs0 hb0 h8 h9 hlm hl0 hlen
      have hMlen : ∀ p : List Int, (memory (withMemory γ (emitBytes (memory γ) buf os p))).length =
          (memory γ).length := fun p => by rw [memory_withMemory, ex_emitBytes_length]
      have blkG : ∀ p : List Int, EncoderBlock (withMemory γ (emitBytes (memory γ) buf os p)) hse :=
        fun p => ex_encBlock_withMemory blk (ex_emitBytes_length _ _ _ _)
      have hlE : ∀ c b : Int, (exWB (encOf γ hse) (c) (b)).index.length = 512 ∧
          (exWB (encOf γ hse) (c) (b)).buffer.length = 512 := fun _ _ => hl
      wp_step
      wp_while_framed (fun τ => ∃ (c b : Int) (p : List Int) (t : Nat),
        τ.glob = putEnc (withMemory γ (emitBytes (memory γ) buf os p)) hse
          (exWB (encOf γ hse) (c) (b)) ∧
        -1 ≤ τ.loc "i" ∧ τ.loc "i" < count ∧ b = 2 ^ t ∧ t < 8 ∧ τ.loc "i" + 1 ≤ t + 8 ∧
        p.length + (if (t : Int) + 1 ≤ τ.loc "i" + 1 then 1 else 0) ≤ 1 ∧
        EncoderModel.pushBitsLoop bits (τ.loc "i" + 1).toNat c b p =
          EncoderModel.pushBitsLoop bits count.toNat (encOf γ hse).currentByte (encOf γ hse).bitIndex [])
      case init =>
        refine ⟨(encOf γ hse).currentByte, (encOf γ hse).bitIndex, [], s, ?_, ?_, ?_, hbi, hs8, ?_, ?_, ?_⟩
        · show γ = putEnc (withMemory γ (memory γ)) hse (encOf γ hse)
          rw [withMemory_self]; exact hg0
        all_goals wp_eval
        all_goals try omega
        · split <;> simp
        · rw [show count - 1 + 1 = count by omega]
      case guard => intro τ _ _; exact ⟨_, rfl⟩
      case body =>
        intro τ ⟨c, b, p, t, hg, hi1, hi2, hbt, ht8, hk, hpl, heq⟩ hA hb
        have hhse : τ.loc "hse" = hse := by have := hA.loc "hse" rfl; wp_eval at this; exact this
        have hbits : τ.loc "bits" = bits := by have := hA.loc "bits" rfl; wp_eval at this; exact this
        have hbuf : τ.loc "buf" = buf := by have := hA.loc "buf" rfl; wp_eval at this; exact this
        have hos : τ.loc "output_size" = os := by
          have := hA.loc "output_size" rfl; wp_eval at this; exact this
        wp_eval at hb
        obtain ⟨hlmG, -, -, -, -, -, -, -, -, -, h8', h9'⟩ := enc_fields hg (blkG p) (hlE c b)
        rw [exWB_c] at h8'; rw [exWB_b] at h9'
        rw [hMlen] at hlmG
        rw [show (τ.loc "i" + 1).toNat = (τ.loc "i").toNat + 1 by omega] at heq
        simp only [EncoderModel.pushBitsLoop] at heq
        refine WpD.seq (fun τ' => τ'.loc = τ.loc ∧ τ'.glob = putEnc (withMemory γ (emitBytes (memory γ) buf os p)) hse
          (exWB (encOf γ hse) (if BV.binaryTotal 32 .and bits (BV.binaryTotal 32 .shl 1 ((τ.loc "i").toNat : Int)) ≠ 0 then BV.binaryTotal 8 .or c b else c) b)) ?_ ?_
        · wp_if hc
          · rw [hbits] at hc
            have hm : BV.binaryTotal 32 .and bits (BV.binaryTotal 32 .shl 1 ((τ.loc "i").toNat : Int)) ≠ 0 := by
              rw [bvT_and, bvT_shl, show ((τ.loc "i").toNat : Int) = τ.loc "i" by omega]
              simp only [Int.reducePow]; exact hc
            refine store_g (i := hse + 8) (v := BV.binaryTotal 8 .or c b) (by wp_eval [hhse])
              (by wp_eval [hhse, h8', h9', hlmG, bvT_or]; omega) (by omega) (by rw [hlmG]; omega)
              (enc_st hg (blkG p) (hlE c b) 8 (by omega) (by omega) ?_) ⟨rfl, rfl⟩
            rw [if_pos hm]; exact enc_set_8 (exWB (encOf γ hse) c b) _
          · rw [hbits] at hc
            have hm : ¬ (BV.binaryTotal 32 .and bits (BV.binaryTotal 32 .shl 1 ((τ.loc "i").toNat : Int)) ≠ 0) :=
              by rw [bvT_and, bvT_shl, show ((τ.loc "i").toNat : Int) = τ.loc "i" by omega]
                 simp only [Int.reducePow, ne_eq, Decidable.not_not]; exact hc
            exact WpD.skip ⟨rfl, by rw [if_neg hm]; exact hg⟩
        · rintro τ1 ⟨hl1, hg1⟩
          generalize hc' : (if BV.binaryTotal 32 .and bits (BV.binaryTotal 32 .shl 1 ((τ.loc "i").toNat : Int)) ≠ 0 then BV.binaryTotal 8 .or c b else c) = c' at hg1 heq
          obtain ⟨hlm1, -, -, -, -, -, -, -, -, -, -, h91⟩ := enc_fields hg1 (blkG p) (hlE c' b)
          rw [exWB_b] at h91
          rw [hMlen] at hlm1
          have hb' : BV.binaryTotal 8 .lshr b 1 = if t = 0 then 0 else 2 ^ (t - 1) := by
            rw [hbt, bvT_lshr]
            rcases t with _ | _ | _ | _ | _ | _ | _ | _ | t
            all_goals first | rfl | omega
          refine store_seq_g (i := hse + 9) (v := BV.binaryTotal 8 .lshr b 1) (by wp_eval [hl1, hhse])
            (by wp_eval [hl1, hhse, h91, hlm1, bvT_lshr]; omega) (by omega) (by rw [hlm1]; omega)
            (enc_st (e' := exWB (encOf γ hse) c' (BV.binaryTotal 8 .lshr b 1)) hg1 (blkG p) (hlE c' b)
              9 (by omega) (by omega) (enc_set_9 (exWB (encOf γ hse) c' b) _)) ?_
          generalize hb2 : BV.binaryTotal 8 .lshr b 1 = b2 at hb' heq ⊢
          obtain ⟨hlm2, -, -, -, -, -, -, -, -, -, -, h92⟩ :=
            enc_fields (rfl (a := putEnc (withMemory γ (emitBytes (memory γ) buf os p)) hse
              (exWB (encOf γ hse) (c') (b2)))) (blkG p) (hlE c' b2)
          rw [hMlen] at hlm2
          by_cases ht0 : t = 0
          · subst ht0
            simp only [↓reduceIte] at hb'
            subst hb'
            simp only [↓reduceIte] at heq
            have hp : p = [] := List.eq_nil_of_length_eq_zero (by split at hpl <;> omega)
            subst hp
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := show (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) from E
            have hmG : memory (withMemory γ (emitBytes (memory γ) buf os [])) = memory γ := by
              rw [memory_withMemory]; rfl
            wp_if hz
            · refine WpD.seq_assoc ?_
              refine store_seq_g (i := hse + 9) (v := 128) (by wp_eval [hl1, hhse]) (by wp_eval)
                (by omega) (by rw [hlm2]; omega)
                (enc_st (e' := exWB (encOf γ hse) c' 128) rfl (blkG []) (hlE c' 0) 9 (by omega) (by omega)
                  (enc_set_9 (exWB (encOf γ hse) c' 0) _)) ?_
              refine WpD.seq_assoc ?_
              refine WpD.seq_wp ?_
              refine ex_emit3 (γ' := withMemory γ (emitBytes (memory γ) buf os [])) (os := os) (buf := buf)
                (Y := c') rfl (blkG []) (hlE c' 128) (by simp only [hl1, hos]) (by simp only [hl1, hbuf])
                ho0 (by rw [hmG]; exact e7) e1 (by rw [hmG]; exact hc0) (by rw [hmG]; exact e6)
                (by rw [hmG]; exact e4) (by rw [hmG]; exact e5) (by rw [hmG]; exact e2) (by rw [hmG]; exact e3)
                ?_ rfl ?_
              · intro g hg'
                obtain ⟨hlx, -, -, -, -, -, -, -, -, -, h8x, -⟩ :=
                  enc_fields hg' (ex_encBlock_withMemory (blkG []) (by simp)) (hlE c' 128)
                rw [exWB_c] at h8x; rw [memory_withMemory, List.length_set, hmG] at hlx
                wp_eval [hl1, hhse, h8x, hlx]; omega
              · have blk4 : EncoderBlock (withMemory (withMemory γ (emitBytes (memory γ) buf os []))
                    (emitByte (memory (withMemory γ (emitBytes (memory γ) buf os []))) buf os c')) hse :=
                  ex_encBlock_withMemory (blkG []) (by simp [emitByte])
                have hlm4 := enc_len rfl blk4 (hlE c' 128)
                have hlm4' : (memory (withMemory (withMemory γ (emitBytes (memory γ) buf os []))
                    (emitByte (memory (withMemory γ (emitBytes (memory γ) buf os []))) buf os c'))).length =
                    (memory γ).length := by
                  rw [memory_withMemory, hmG, emitByte]; simp only [List.length_set]
                rw [hlm4'] at hlm4
                refine store_seq_g (i := hse + 8) (v := 0) (by wp_eval [hl1, hhse]) (by wp_eval)
                  (by omega) (Nat.lt_of_lt_of_le (by omega : (hse + 8).toNat < (memory γ).length)
                    (Nat.le_of_eq hlm4.symm))
                  (enc_st (e' := exWB (encOf γ hse) 0 128) rfl blk4 (hlE c' 128) 8 (by omega) (by omega)
                    (enc_set_8 (exWB (encOf γ hse) c' 128) _)) ?_
                refine WpD.lassign (v := τ.loc "i" - 1) (by wp_eval [hl1]) ?_
                refine ⟨0, 128, [c'], 7, ?_, ?_, ?_, rfl, by omega, ?_, ?_, ?_⟩
                · show putEnc _ hse _ = putEnc (withMemory γ (emitByte (memory γ) buf os c')) hse _
                  rw [withMemory_withMemory, hmG]
                all_goals wp_eval
                all_goals try omega
                · split <;> simp <;> omega
                · rw [show (τ.loc "i" - 1 + 1).toNat = (τ.loc "i").toNat by omega]; simpa using heq
            · exfalso; simp only [hl1, hhse, h92, exWB_b, hlm2] at hz; exact hz.2 trivial
            · simp only [hl1, hhse]; refine ⟨by omega, ?_⟩; rw [hlm2]; omega
          · simp only [ht0, ↓reduceIte] at hb'
            subst hb'
            have hne : (2 : Int) ^ (t - 1) ≠ 0 := by
              have := Lib.two_pow_pos (t - 1); omega
            simp only [hne, ↓reduceIte] at heq
            wp_if hz
            · exfalso; simp only [hl1, hhse, h92, exWB_b] at hz; omega
            · refine WpD.skip_seq (WpD.lassign (v := τ.loc "i" - 1) (by wp_eval [hl1]) ?_)
              refine ⟨c', 2 ^ (t - 1), p, t - 1, rfl, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
              all_goals wp_eval
              all_goals try omega
              · split <;> split at hpl <;> omega
              · rw [show (τ.loc "i" - 1 + 1).toNat = (τ.loc "i").toNat by omega]; exact heq
            · simp only [hl1, hhse, hlm2]; omega
      case exit =>
        intro τ ⟨c, b, p, t, hg, hi1, hi2, hbt, ht8, hk, hpl, heq⟩ hA hb
        wp_eval at hb
        rw [show τ.loc "i" + 1 = 0 by omega] at heq
        simp only [EncoderModel.pushBitsLoop, Int.toNat_zero] at heq
        simp only [void_post_ok]
        rw [show EncoderModel.pushBits (encOf γ hse) count bits =
            (exWB (encOf γ hse) (c) (b), p) by
          simp only [EncoderModel.pushBits, if_neg hng, ← heq]; rfl, hg]
        refine ex_final_emit blk hl hoa (by simpa [cell] using hc0) ?_
        have : p.length ≤ 1 := by split at hpl <;> omega
        simp only [cell, List.getD_eq_getElem?_getD]; omega
    · intro _; simp only [memory] at fit; omega
  · exact hpre.elim

end HS

theorem heatshrink_encoder_push_bits_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderPushBits.contract Heatshrink.Specs.library.table "encoder_push_bits" :=
  HS.encoderPushBits_wp
