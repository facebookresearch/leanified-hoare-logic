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

theorem region_length {state : Globals} {src n : Int} (h : RegionValid state src n) :
    (region state src n).length = n.toNat := by
  obtain ⟨h0, h1, h2⟩ := h
  simp [region]; omega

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

theorem retv_seq {F : ProcTable} {Γ : Contracts} {σ : State} {e : Expr} {c : Cmd}
    {Q : Exit → Prop} {v : Int} (he : evalExpr e σ = .ok v) (h : Q (.ret (some v) σ)) :
    WpD F Γ (.seq (.retv e) c) Q σ :=
  WpD.seq (fun _ => False) (WpD.retv he h) (fun _ h => h.elim)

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

theorem enc_set_0 (e : Enc) (v : Int) : { e with inputSize := v }.cells = e.cells.set 0 v := by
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

theorem ex_encBlock_withMemory {γ : GlobalState} {hse : Int} {m : List Int}
    (blk : EncoderBlock γ hse) (h : m.length = (memory γ).length) :
    EncoderBlock (withMemory γ m) hse := by
  obtain ⟨h1, h2, h3, h4⟩ := blk
  exact ⟨h1, h2, h3, by rw [memory_withMemory, h]; exact h4⟩

/-- Close a conjunction of trivial facts and reflexive equations. -/
macro "ex_triv" : tactic =>
  `(tactic| (first | trivial | exact ⟨trivial, trivial⟩ | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | exact ⟨rfl, rfl⟩))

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

theorem ex_idx {l : List Int} {a b : Nat} (h : a = b) : l[a]? = l[b]? := by rw [h]

theorem ex_wb_mid2 {m P B Y : List Int} {b : Int} (k : Nat) (hY : k + Y.length ≤ B.length)
    (fit : b.toNat + P.length + B.length ≤ m.length) (h0 : 0 ≤ b) :
    writeBlock (writeBlock m b (P ++ B)) (b + P.length + k) Y =
      writeBlock m b (P ++ writeBlock B k Y) := by
  apply List.ext_getElem?
  intro i
  have e1 : (b + (P.length : Int) + (k : Int)).toNat = b.toNat + P.length + k := by omega
  simp only [writeBlock, e1, List.getElem?_append, List.length_append, List.length_take,
    List.getElem?_take, List.getElem?_drop, List.length_drop, Int.toNat_natCast]
  repeat' split
  all_goals first | rfl | omega | exact ex_idx (by omega) | skip

theorem ex_putEnc_set {γ : GlobalState} {hse : Int} {e : Enc} {a : Nat} {v : Int}
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (ha : a < hse.toNat ∨ hse.toNat + 1035 ≤ a) :
    putEnc (withMemory γ ((memory γ).set a v)) hse e =
      withMemory γ ((putEncMem (memory γ) hse e).set a v) := by
  have fit := blk.2.2.2; rw [encSize] at fit
  rw [putEnc, memory_withMemory, withMemory_withMemory, putEncMem, putEncMem,
    set_writeBlock (by rw [enc_cells_length, hl.1, hl.2]; simpa using fit)
      (by rw [enc_cells_length, hl.1, hl.2]; omega)]

theorem ex_if_assign {F : ProcTable} {Γ : Contracts} {b : BExpr} {x : Var} {e1 e2 : Expr} {c : Cmd}
    {Q : Exit → Prop} {σ : State} {bv : Bool} {v : Int}
    (hb : evalBExpr b σ = .ok bv) (h1 : bv = true → evalExpr e1 σ = .ok v)
    (h2 : bv = false → evalExpr e2 σ = .ok v)
    (k : WpD F Γ c Q (σ.updLocal x v)) :
    WpD F Γ (.seq (.ite b (.lassign x e1) (.lassign x e2)) c) Q σ := by
  refine WpD.seq_wp ?_
  cases bv
  · exact .ite_false hb (.lassign (h2 rfl) k)
  · exact .ite_true hb (.lassign (h1 rfl) k)

theorem encoderSink_wp :
    ProcWp CT EncoderSink.contract PT "heatshrink_encoder_sink" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderSink.contract, ReturnSpec.toContract, EncoderSink.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hse inBuf size inputSize
    obtain ⟨⟨blk, wf⟩, hib, his, hsz, hrv1, hrv2, hpd⟩ := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, encSize] at hpd
    obtain ⟨⟨d1, d2⟩, d3, -⟩ := hpd
    obtain ⟨hlm, h0f, -, -, -, -, -, -, h6f, h7f, -⟩ := enc_fields hg0 blk hl
    obtain ⟨-, -, -, hin0, hin, -⟩ := wf
    clear hl0
    simp only [heatshrink_encoder_sink, heatshrink_encoder_sinkBody]
    wp_if hz
    · exfalso; omega
    refine WpD.skip_seq ?_
    wp_call
    case pre => simpa [EncoderIsFinishing.spec, calleeEntry_def] using blk
    case post =>
      intro v γ' h
      simp only [EncoderIsFinishing.spec, calleeEntry_def] at h
      obtain ⟨rfl, hγ⟩ := h
      subst γ'
      have b7 : 0 ≤ hse + 7 ∧ (hse + 7).toNat < (γ.arrs "mem").length := by
        simp only [memory] at fit; constructor <;> omega
      wp_if hf
      · refine retv_seq rfl ?_
        simp only [returning_post_ret_some, EncoderModel.sink, Encoder.FLAG_IS_FINISHING] at hf ⊢
        simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, Encoder.SINK_ERROR_MISUSE, withMemory_self]
        ex_triv
      refine WpD.skip_seq ?_
      wp_if hs
      · refine retv_seq rfl ?_
        simp only [returning_post_ret_some, EncoderModel.sink, Encoder.FLAG_IS_FINISHING] at hf hs ⊢
        rw [h7f] at hs
        simp only [hf, hs.2, Encoder.NOT_FULL, ne_eq, not_false_eq_true, not_true_eq_false, ite_self, ↓reduceIte,
          Encoder.SINK_ERROR_MISUSE, withMemory_self]
        ex_triv
      · refine WpD.skip_seq ?_
        rw [h7f] at hs
        have hst : (encOf γ hse).state = 0 := hs.2
        clear hs
        wp_call
        case pre => simp [EncoderGetInputOffset.spec]
        case post =>
          intro v γ' h
          simp only [EncoderGetInputOffset.spec, calleeEntry_def] at h
          obtain ⟨rfl, hγ⟩ := h
          subst γ'
          refine WpD.lassign_seq (v := (256 + (encOf γ hse).inputSize) % 65536)
            (by wp_eval [h0f, hlm]; simp only [memory] at fit; omega) ?_
          wp_call
          case pre => simp [EncoderGetInputBufferSize.spec]
          case post =>
            intro v γ' h
            simp only [EncoderGetInputBufferSize.spec, calleeEntry_def] at h
            obtain ⟨rfl, hγ⟩ := h
            subst γ'
            refine WpD.lassign_seq (v := (256 - (encOf γ hse).inputSize) % 65536)
              (by wp_eval [h0f, hlm]; simp only [memory] at fit; omega) ?_
            have hW : (256 + (encOf γ hse).inputSize) % 65536 = 256 + (encOf γ hse).inputSize := by omega
            have hR : (256 - (encOf γ hse).inputSize) % 65536 = 256 - (encOf γ hse).inputSize := by omega
            rw [hW, hR]
            obtain ⟨hsz0, hsz1⟩ := hsz
            refine ex_if_assign
              (bv := decide (256 - (encOf γ hse).inputSize < size))
              (v := if 256 - (encOf γ hse).inputSize < size then 256 - (encOf γ hse).inputSize else size)
              ?hb ?h1 ?h2 ?_
            case hb =>
              wp_eval
              simp only [decide_eq_decide]; omega
            case h1 =>
              intro h
              simp only [decide_eq_true_eq] at h
              wp_eval [h]
            case h2 =>
              intro h
              simp only [decide_eq_false_iff_not] at h
              wp_eval [h]
              omega
            have hnf : 0 ≤ (if 256 - (encOf γ hse).inputSize < size then 256 - (encOf γ hse).inputSize else size) ∧
                (if 256 - (encOf γ hse).inputSize < size then 256 - (encOf γ hse).inputSize else size) ≤
                  256 - (encOf γ hse).inputSize ∧
                (if 256 - (encOf γ hse).inputSize < size then 256 - (encOf γ hse).inputSize else size) ≤ size := by
              split <;> omega
            generalize hn : (if 256 - (encOf γ hse).inputSize < size then 256 - (encOf γ hse).inputSize else size) = n at hnf
            obtain ⟨hn0, hn1, hn2⟩ := hnf
            obtain ⟨hib0, -, hibfit⟩ := hrv1
            obtain ⟨his0, -, hisfit⟩ := hrv2
            wp_call
            case pre =>
              simp only [Memcpy.spec, calleeEntry_def, updLocal_glob]
              refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, ?_⟩, ⟨by omega, by omega, ?_⟩,
                by unfold Disjoint; omega⟩ <;> simp only [memory] at fit hibfit ⊢ <;> omega
            case post =>
              intro γ' h
              simp only [Memcpy.spec, calleeEntry_def, updLocal_glob] at h
              have hrl : (region γ inBuf n).length = n.toNat :=
                region_length ⟨hib0, hn0, by simp only [memory] at hibfit ⊢; omega⟩
              generalize hYm : List.map (BV.norm 8) (region γ inBuf n) = Ym at h
              have hYl : (256 + (encOf γ hse).inputSize).toNat + Ym.length ≤ (encOf γ hse).buffer.length := by
                rw [← hYm, List.length_map, hrl, hl.2]; omega
              have hc := ex_cells_buf (encOf γ hse) hl.1
              have hP : ((encOf γ hse).cells.take 523).length = 523 := by
                rw [List.length_take, enc_cells_length, hl.1, hl.2]; rfl
              have hm : writeBlock (memory γ) hse ((encOf γ hse).cells.take 523 ++ (encOf γ hse).buffer) =
                  memory γ := by
                rw [← hc]; exact putEncMem_encOf blk
              have hwb := ex_wb_mid2 (m := memory γ) (P := (encOf γ hse).cells.take 523)
                (B := (encOf γ hse).buffer) (Y := Ym) (b := hse) _ hYl
                (by rw [hP, hl.2]; simp only [memory] at fit ⊢; omega) (by omega)
              rw [hP, hm] at hwb
              have hj : hse + ((523 : Nat) : Int) + (((256 + (encOf γ hse).inputSize).toNat : Nat) : Int) =
                  hse + 523 + (256 + (encOf γ hse).inputSize) := by omega
              rw [hj] at hwb
              have hγ' : γ' = putEnc γ hse { encOf γ hse with buffer := (writeBlock (encOf γ hse).buffer (((256 + (encOf γ hse).inputSize).toNat : Nat) : Int) Ym) } := by
                rw [h, putEnc, putEncMem, ex_cells_setbuf _ _ hl.1, ← hwb]
              have hlE : ({ encOf γ hse with buffer := (writeBlock (encOf γ hse).buffer (((256 + (encOf γ hse).inputSize).toNat : Nat) : Int) Ym) }).index.length = 512 ∧
                  ({ encOf γ hse with buffer := (writeBlock (encOf γ hse).buffer (((256 + (encOf γ hse).inputSize).toNat : Nat) : Int) Ym) }).buffer.length = 512 := by
                refine ⟨hl.1, ?_⟩
                show (writeBlock (encOf γ hse).buffer _ Ym).length = 512
                rw [writeBlock_length (by simp; omega), hl.2]
              generalize hE1 : { encOf γ hse with buffer := (writeBlock (encOf γ hse).buffer (((256 + (encOf γ hse).inputSize).toNat : Nat) : Int) Ym) } = E1 at hγ' hlE
              have hE1i : E1.inputSize = (encOf γ hse).inputSize := by rw [← hE1]
              have hE1s : E1.state = (encOf γ hse).state := by rw [← hE1]
              have ha : inputSize.toNat < hse.toNat ∨ hse.toNat + 1035 ≤ inputSize.toNat := by omega
              have blk2 : EncoderBlock (withMemory γ ((memory γ).set inputSize.toNat n)) hse :=
                ex_encBlock_withMemory blk (by simp only [List.length_set])
              refine store_seq_g (i := inputSize) (v := n) (by wp_eval) (by wp_eval) his0 ?_
                (enc_st_out hγ' blk hlE ha) ?_
              · rw [enc_len hγ' blk hlE]; simp only [memory] at hisfit ⊢; omega
              obtain ⟨-, h0x, -⟩ := enc_fields (rfl (a := putEnc (withMemory γ ((memory γ).set inputSize.toNat n)) hse E1)) blk2 hlE
              refine ex_sfs 0 (((encOf γ hse).inputSize + n) % 65536) rfl blk2 hlE (by decide)
                (by wp_eval <;> rfl) ?_ (enc_set_0 _ _) ?_
              · wp_eval [h0x, hE1i]
                rw [enc_len rfl blk2 hlE, memory_withMemory, List.length_set]
                simp only [memory] at fit ⊢; omega
              have hlE2 : ({ E1 with inputSize := ((encOf γ hse).inputSize + n) % 65536 }).index.length = 512 ∧
                  ({ E1 with inputSize := ((encOf γ hse).inputSize + n) % 65536 }).buffer.length = 512 := hlE
              have hE2s : ({ E1 with inputSize := ((encOf γ hse).inputSize + n) % 65536 }).state = 0 := by
                rw [← hst, ← hE1s]
              generalize hE2 : { E1 with inputSize := ((encOf γ hse).inputSize + n) % 65536 } = E2 at hlE2 hE2s
              have hfin : ∀ E : Enc, E.index.length = 512 ∧ E.buffer.length = 512 →
                  putEnc (withMemory γ ((memory γ).set inputSize.toNat n)) hse E =
                    withMemory γ ((putEncMem (memory γ) hse E).set inputSize.toNat n) :=
                fun E hlx => ex_putEnc_set blk hlx ha
              simp only [Encoder.FLAG_IS_FINISHING] at hf
              have hreg : region γ inBuf n = (region γ inBuf size).take n.toNat := by
                unfold region; rw [List.take_take]; congr 1; omega
              have hR2 : (256 - (encOf γ hse).inputSize) % 18446744073709551616 = 256 - (encOf γ hse).inputSize := by omega
              have hS2 : size % 18446744073709551616 = size := by omega
              have hW2 : (((256 + (encOf γ hse).inputSize).toNat : Nat) : Int) = 256 + (encOf γ hse).inputSize := by omega
              have hn' : (if 256 - (encOf γ hse).inputSize < size then 256 - (encOf γ hse).inputSize else size % 65536) = n := by
                rw [← hn]; split <;> omega
              wp_if hc
              · refine ex_sfs 7 1 rfl blk2 hlE2 (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_7 _ _) ?_
                refine WpD.retv rfl ?_
                simp only [returning_post_ret_some]
                rw [hfin]
                · subst hE2 hE1 hYm
                  rw [hreg, hW2]
                  simp only [EncoderModel.sink, hf, hst, Encoder.NOT_FULL, ne_eq, not_true_eq_false,
                    ite_false, bvR_ult, bvT_sub, bvT_add, bvN_def, Int.reducePow, hR, hW,
                    Encoder.SINK_OK, Encoder.FILLED, hR2, hS2, decide_eq_true_eq, hn', hc,
                    Encoder.FLAG_IS_FINISHING, ite_true, not_false_eq_true]
                  ex_triv
                · exact hlE2
              · refine WpD.skip_seq ?_
                refine WpD.retv rfl ?_
                simp only [returning_post_ret_some]
                rw [hfin]
                · subst hE2 hE1 hYm
                  rw [hreg, hW2]
                  simp only [EncoderModel.sink, hf, hst, Encoder.NOT_FULL, ne_eq, not_true_eq_false,
                    ite_false, bvR_ult, bvT_sub, bvT_add, bvN_def, Int.reducePow, hR, hW,
                    Encoder.SINK_OK, Encoder.FILLED, hR2, hS2, decide_eq_true_eq, hn', hc,
                    Encoder.FLAG_IS_FINISHING, ite_true, not_false_eq_true]
                  ex_triv
                · exact hlE2
      · exact b7
  · exact hpre.elim

end HS

theorem heatshrink_heatshrink_encoder_sink_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderSink.contract Heatshrink.Specs.library.table "heatshrink_encoder_sink" :=
  HS.encoderSink_wp
