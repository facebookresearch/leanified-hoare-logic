set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem bvT_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp [BV.binaryTotal, Lib.bvBinop_or]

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

theorem enc_set_6 (e : Enc) (v : Int) : { e with flags := v }.cells = e.cells.set 6 v := by
  simp [Enc.cells]

theorem enc_set_7 (e : Enc) (v : Int) : { e with state := v }.cells = e.cells.set 7 v := by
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

/-- Close a conjunction of trivial facts and reflexive equations. -/
macro "ex_triv" : tactic =>
  `(tactic| (first | trivial | exact ⟨trivial, trivial⟩ | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨rfl, rfl⟩))

theorem encoderFinish_wp :
    ProcWp CT EncoderFinish.contract PT "heatshrink_encoder_finish" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderFinish.contract, ReturnSpec.toContract, EncoderFinish.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hse
    have blk : EncoderBlock γ hse := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    have b6 : (hse + 6).toNat < (memory γ).length := by omega
    have b7 : (hse + 7).toNat < (memory γ).length := by omega
    obtain ⟨hlm, -, -, -, -, -, -, -, h6, h7, -⟩ := enc_fields hg0 blk hl
    clear hl0 fit hpre
    simp only [memory] at b6 b7
    simp only [heatshrink_encoder_finish, heatshrink_encoder_finishBody]
    wp_if hz
    · exfalso; omega
    · refine WpD.skip_seq ?_
      refine store_seq_g (i := hse + 6) (v := BV.binaryTotal 8 .or (encOf γ hse).flags 1)
        (by wp_eval) (by wp_eval [h6, hlm, bvT_or]; omega) (by omega) b6
        (enc_st (e' := { encOf γ hse with flags := (BV.binaryTotal 8 .or (encOf γ hse).flags 1) })
          hg0 blk hl 6 (by decide) (by simp) (enc_set_6 _ _)) ?_
      have hl2 : ({ encOf γ hse with flags := (BV.binaryTotal 8 .or (encOf γ hse).flags 1) }).index.length = 512 ∧
          ({ encOf γ hse with flags := (BV.binaryTotal 8 .or (encOf γ hse).flags 1) }).buffer.length = 512 := hl
      generalize he1 : { encOf γ hse with flags := (BV.binaryTotal 8 .or (encOf γ hse).flags 1) } = e1 at hl2 ⊢
      have hst : e1.state = (encOf γ hse).state := by rw [← he1]
      obtain ⟨hlm1, -, -, -, -, -, -, -, -, h71, -⟩ := enc_fields rfl blk hl2 (hse := hse) (e := e1)
      rw [hst] at h71
      have hlm1' : ((putEnc γ hse e1).arrs "mem").length = (γ.arrs "mem").length := by
        rw [hlm1]; rfl
      wp_if hs0
      · simp only [h71] at hs0
        refine store_seq_g (i := hse + 7) (v := 1) (g' := putEnc γ hse { e1 with state := 1 })
          ?hi ?hv (by omega) ?hb ?hg ?_
        case hg => exact enc_st rfl blk hl2 7 (by decide) (by simp) (enc_set_7 _ _)
        case hi => wp_eval
        case hv => wp_eval
        case hb => show _ < ((putEnc γ hse e1).arrs "mem").length; rw [hlm1']; exact b7
        have hl3 : ({ e1 with state := 1 }).index.length = 512 ∧ ({ e1 with state := 1 }).buffer.length = 512 := hl2
        obtain ⟨hlm3, -, -, -, -, -, -, -, -, h73, -⟩ := enc_fields rfl blk hl3 (hse := hse) (e := { e1 with state := 1 })
        wp_if h9
        · exfalso; simp only [h73] at h9; omega
        · refine WpD.retv (v := 1) rfl ?_
          simp only [returning_post_ret_some, EncoderModel.finish, he1, hs0.2, ↓reduceIte, Encoder.NOT_FULL, Encoder.FLAG_IS_FINISHING, Encoder.DONE,
            Encoder.FINISH_DONE, Encoder.FINISH_MORE, Encoder.FILLED]
          subst he1
          ex_triv
        · simp only [hlm3]; constructor <;> omega
      · simp only [h71] at hs0
        have hs0' : ¬ (encOf γ hse).state = 0 := hs0.2
        refine WpD.skip_seq ?_
        wp_if h9
        · simp only [h71] at h9
          refine WpD.retv (v := 0) rfl ?_
          simp only [returning_post_ret_some, EncoderModel.finish, ← he1, hs0', h9.2, ↓reduceIte, Encoder.NOT_FULL, Encoder.FLAG_IS_FINISHING, Encoder.DONE,
            Encoder.FINISH_DONE, Encoder.FINISH_MORE, Encoder.FILLED]
          ex_triv
        · simp only [h71] at h9
          refine WpD.retv (v := 1) rfl ?_
          simp only [returning_post_ret_some, EncoderModel.finish, ← he1, hs0', h9.2, ↓reduceIte, Encoder.NOT_FULL, Encoder.FLAG_IS_FINISHING, Encoder.DONE,
            Encoder.FINISH_DONE, Encoder.FINISH_MORE, Encoder.FILLED]
          ex_triv
        · rw [hlm1']; constructor <;> omega
      · rw [hlm1']; constructor <;> omega
  · exact hpre.elim

end HS

theorem heatshrink_heatshrink_encoder_finish_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderFinish.contract Heatshrink.Specs.library.table "heatshrink_encoder_finish" :=
  HS.encoderFinish_wp
