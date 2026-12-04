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

theorem enc_set_0 (e : Enc) (v : Int) : { e with inputSize := v }.cells = e.cells.set 0 v := by
  simp [Enc.cells]

theorem enc_set_1 (e : Enc) (v : Int) : { e with matchScanIndex := v }.cells = e.cells.set 1 v := by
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

theorem ex_cells_buf (e : Enc) (hl : e.index.length = 512) :
    e.cells = e.cells.take 523 ++ e.buffer := by
  have : e.cells = ([e.inputSize, e.matchScanIndex, e.matchLength, e.matchPos, e.outgoingBits,
    e.outgoingBitsCount, e.flags, e.state, e.currentByte, e.bitIndex, e.indexSize] ++ e.index) ++
      e.buffer := rfl
  rw [this, List.take_left' (by simp [hl])]

theorem ex_cells_setbuf (e : Enc) (X : List Int) (hl : e.index.length = 512) :
    ({ e with buffer := X }).cells = e.cells.take 523 ++ X := by
  have : e.cells = ([e.inputSize, e.matchScanIndex, e.matchLength, e.matchPos, e.outgoingBits,
    e.outgoingBitsCount, e.flags, e.state, e.currentByte, e.bitIndex, e.indexSize] ++ e.index) ++
      e.buffer := rfl
  rw [this, List.take_left' (by simp [hl])]; rfl

/-- A store to one cell of the encoder block, in the glob form. -/
theorem ex_sfs {F : ProcTable} {Γ : Contracts} {σ : State} {γ : GlobalState} {hse : Int}
    {e e' : Enc} {idx val : Expr} {c : Cmd} {Q : Exit → Prop} (k : Nat) (v : Int)
    (hg : σ.glob = putEnc γ hse e) (blk : EncoderBlock γ hse)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512) (hk : k < 1035)
    (hidx : evalExpr idx σ = .ok (hse + k)) (hval : evalExpr val σ = .ok v)
    (hc : e'.cells = e.cells.set k v)
    (cont : WpD F Γ c Q ⟨putEnc γ hse e', σ.loc⟩) :
    WpD F Γ (.seq (.store "mem" idx val) c) Q σ := by
  have fit := blk.2.2.2; rw [encSize] at fit
  have h1 := blk.1
  refine store_seq_g hidx hval (by omega) ?_ (enc_st hg blk hl k hk rfl hc) cont
  rw [enc_len hg blk hl]; simp only [memory] at fit ⊢; omega

theorem ex_sf {F : ProcTable} {Γ : Contracts} {σ : State} {γ : GlobalState} {hse : Int}
    {e e' : Enc} {idx val : Expr} {Q : Exit → Prop} (k : Nat) (v : Int)
    (hg : σ.glob = putEnc γ hse e) (blk : EncoderBlock γ hse)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512) (hk : k < 1035)
    (hidx : evalExpr idx σ = .ok (hse + k)) (hval : evalExpr val σ = .ok v)
    (hc : e'.cells = e.cells.set k v)
    (cont : Q (.ok ⟨putEnc γ hse e', σ.loc⟩)) :
    WpD F Γ (.store "mem" idx val) Q σ := by
  have fit := blk.2.2.2; rw [encSize] at fit
  have h1 := blk.1
  refine store_g hidx hval (by omega) ?_ (enc_st hg blk hl k hk rfl hc) cont
  rw [enc_len hg blk hl]; simp only [memory] at fit ⊢; omega

theorem ex_idx {l : List Int} {a b : Nat} (h : a = b) : l[a]? = l[b]? := by rw [h]

theorem ex_wb_mid {m P B Y : List Int} {b : Int} (hY : Y.length ≤ B.length)
    (fit : b.toNat + P.length + B.length ≤ m.length) (h0 : 0 ≤ b) :
    writeBlock (writeBlock m b (P ++ B)) (b + P.length) Y = writeBlock m b (P ++ writeBlock B 0 Y) := by
  apply List.ext_getElem?
  intro i
  have e1 : (b + (P.length : Int)).toNat = b.toNat + P.length := by omega
  simp only [writeBlock, e1, List.getElem?_append, List.length_append, List.length_take,
    List.getElem?_take, List.getElem?_drop, List.length_drop, Int.toNat_zero, List.take_zero,
    List.nil_append, Nat.zero_add]
  repeat' split
  all_goals first | rfl | omega | exact ex_idx (by omega) | skip

theorem ex_region_buffer {γ : GlobalState} {hse : Int} {e : Enc} {j n : Nat}
    (hm : putEncMem (memory γ) hse e = memory γ) (blk : EncoderBlock γ hse)
    (hl : e.index.length = 512 ∧ e.buffer.length = 512) (hjn : j + n ≤ 512) :
    region γ (hse + 523 + j) n = (e.buffer.drop j).take n := by
  have fit := blk.2.2.2; rw [encSize] at fit
  have h1 := blk.1
  have hc := ex_cells_buf e hl.1
  have hP : (e.cells.take 523).length = 523 := by
    rw [List.length_take, enc_cells_length, hl.1, hl.2]; rfl
  unfold region
  rw [← hm, putEncMem, hc, writeBlock]
  apply List.ext_getElem?
  intro i
  have e1 : (hse + 523 + (j : Int)).toNat = hse.toNat + 523 + j := by omega
  simp only [e1, Int.toNat_natCast, List.getElem?_append, List.length_append, List.length_take,
    List.getElem?_take, List.getElem?_drop, List.length_drop, hP, hl.2]
  repeat' split
  all_goals first | omega | exact ex_idx (by omega) | rfl

theorem encoderSaveBacklog_wp :
    ProcWp CT EncoderSaveBacklog.contract PT "encoder_save_backlog" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderSaveBacklog.contract, VoidSpec.toContract, EncoderSaveBacklog.spec,
    void_pre] at hpre ⊢
  split at hpre
  · rename_i hse
    obtain ⟨blk, wf⟩ := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    obtain ⟨hlm, h0f, -, h1f, -⟩ := enc_fields hg0 blk hl
    obtain ⟨-, -, -, hin0, hin, hm0, hml0, -, hmsiI, -⟩ := wf
    clear hl0
    simp only [encoder_save_backlog, encoder_save_backlogBody]
    wp_call
    case pre => simp [EncoderGetInputBufferSize.spec]
    case post =>
      intro v γ' h
      simp only [EncoderGetInputBufferSize.spec, calleeEntry_def] at h
      obtain ⟨rfl, hγ⟩ := h
      subst γ'
      refine WpD.lassign_seq (v := (encOf γ hse).matchScanIndex) (by wp_eval [h1f, hlm]; omega) ?_
      refine WpD.lassign_seq (v := (256 - (encOf γ hse).matchScanIndex) % 65536) (by wp_eval) ?_
      refine WpD.lassign_seq (v := (256 + (256 - (encOf γ hse).matchScanIndex) % 65536) % 65536)
        (by wp_eval) ?_
      have hmsi : (encOf γ hse).matchScanIndex ≤ 256 := by omega
      have hX : (256 - (256 - (encOf γ hse).matchScanIndex) % 65536) % 18446744073709551616 =
          (encOf γ hse).matchScanIndex := by omega
      have hY : (256 + (256 - (encOf γ hse).matchScanIndex) % 65536) % 65536 =
          512 - (encOf γ hse).matchScanIndex := by omega
      wp_call
      case pre =>
        simp only [Memmove.spec, calleeEntry_def, updLocal_glob, hX, hY]
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, ?_⟩, ⟨by omega, by omega, ?_⟩⟩ <;>
          simp only [memory] at fit ⊢ <;> omega
      case post =>
        intro γ' h
        simp only [Memmove.spec, calleeEntry_def, updLocal_glob, hX, hY] at h
        have hj : hse + 523 + (encOf γ hse).matchScanIndex =
            hse + 523 + (((encOf γ hse).matchScanIndex.toNat : Nat) : Int) := by omega
        have hn : 512 - (encOf γ hse).matchScanIndex =
            (((512 - (encOf γ hse).matchScanIndex).toNat : Nat) : Int) := by omega
        rw [hj, hn, ex_region_buffer (putEncMem_encOf blk) blk hl (by omega)] at h
        generalize hYm : List.map (BV.norm 8) (((encOf γ hse).buffer.drop
          (encOf γ hse).matchScanIndex.toNat).take (512 - (encOf γ hse).matchScanIndex).toNat) = Ym at h
        have hYl : Ym.length ≤ (encOf γ hse).buffer.length := by
          rw [← hYm]; simp only [List.length_map, List.length_take, List.length_drop, hl.2]; omega
        have hc := ex_cells_buf (encOf γ hse) hl.1
        have hP : ((encOf γ hse).cells.take 523).length = 523 := by
          rw [List.length_take, enc_cells_length, hl.1, hl.2]; rfl
        have hm : writeBlock (memory γ) hse ((encOf γ hse).cells.take 523 ++ (encOf γ hse).buffer) =
            memory γ := by
          rw [← hc]; exact putEncMem_encOf blk
        have hwb := ex_wb_mid (m := memory γ) (P := (encOf γ hse).cells.take 523)
          (B := (encOf γ hse).buffer) (Y := Ym) (b := hse) hYl
          (by rw [hP, hl.2]; simp only [memory] at fit ⊢; omega) (by omega)
        rw [hP, hm] at hwb
        have hγ' : γ' = putEnc γ hse { encOf γ hse with buffer := writeBlock (encOf γ hse).buffer 0 Ym } := by
          rw [h, putEnc, putEncMem, ex_cells_setbuf _ _ hl.1, ← hwb]; rfl
        have hlE : ({ encOf γ hse with buffer := writeBlock (encOf γ hse).buffer 0 Ym }).index.length = 512 ∧
            ({ encOf γ hse with buffer := writeBlock (encOf γ hse).buffer 0 Ym }).buffer.length = 512 := by
          refine ⟨hl.1, ?_⟩
          show (writeBlock (encOf γ hse).buffer 0 Ym).length = 512
          rw [writeBlock_length (by simp; omega), hl.2]
        generalize hE1 : { encOf γ hse with buffer := writeBlock (encOf γ hse).buffer 0 Ym } = E1 at hγ' hlE
        have hE1i : E1.inputSize = (encOf γ hse).inputSize := by rw [← hE1]
        refine ex_sfs 1 0 hγ' blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_1 E1 0) ?_
        have hlE2 : ({ E1 with matchScanIndex := 0 }).index.length = 512 ∧
            ({ E1 with matchScanIndex := 0 }).buffer.length = 512 := hlE
        have hE2i : ({ E1 with matchScanIndex := 0 }).inputSize = (encOf γ hse).inputSize := hE1i
        generalize hE2 : { E1 with matchScanIndex := 0 } = E2 at hlE2 hE2i
        obtain ⟨hlx, h0x, -⟩ := enc_fields (rfl (a := putEnc γ hse E2)) blk hlE2
        refine ex_sf 0 (((encOf γ hse).inputSize - (encOf γ hse).matchScanIndex) % 65536) rfl blk hlE2
          (by decide) (by wp_eval <;> rfl) ?_ (enc_set_0 _ _) ?_
        · wp_eval [hX]
          rw [h0x, hE2i]
          refine ⟨⟨by omega, ?_⟩, rfl⟩
          rw [hlx]; simp only [memory] at fit ⊢; omega
        · simp only [void_post_ok]
          subst hE1 hE2 hYm
          simp only [EncoderModel.saveBacklog, bvT_sub, bvT_add, Int.reducePow, hX, hY]
  · exact hpre.elim

end HS

theorem heatshrink_encoder_save_backlog_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderSaveBacklog.contract Heatshrink.Specs.library.table "encoder_save_backlog" :=
  HS.encoderSaveBacklog_wp
