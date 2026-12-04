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

theorem writeBlock_length {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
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

theorem enc_set_2 (e : Enc) (v : Int) : { e with matchLength := v }.cells = e.cells.set 2 v := by
  simp [Enc.cells]

theorem enc_set_4 (e : Enc) (v : Int) : { e with outgoingBits := v }.cells = e.cells.set 4 v := by
  simp [Enc.cells]

theorem enc_set_5 (e : Enc) (v : Int) :
    { e with outgoingBitsCount := v }.cells = e.cells.set 5 v := by
  simp [Enc.cells]

theorem enc_set_6 (e : Enc) (v : Int) : { e with flags := v }.cells = e.cells.set 6 v := by
  simp [Enc.cells]

theorem enc_set_7 (e : Enc) (v : Int) : { e with state := v }.cells = e.cells.set 7 v := by
  simp [Enc.cells]

theorem enc_set_8 (e : Enc) (v : Int) : { e with currentByte := v }.cells = e.cells.set 8 v := by
  simp [Enc.cells]

theorem enc_set_9 (e : Enc) (v : Int) : { e with bitIndex := v }.cells = e.cells.set 9 v := by
  simp [Enc.cells]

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

theorem ex_wb_suffix {m P B X : List Int} {b : Int} (hX : X.length = B.length)
    (fit : b.toNat + P.length + B.length ≤ m.length) (h0 : 0 ≤ b) :
    writeBlock (writeBlock m b (P ++ B)) (b + P.length) X = writeBlock m b (P ++ X) := by
  apply List.ext_getElem?
  intro i
  have e1 : (b + (P.length : Int)).toNat = b.toNat + P.length := by omega
  simp only [writeBlock, e1, List.getElem?_append, List.length_append, List.length_take,
    List.getElem?_take, List.getElem?_drop, List.length_drop, hX]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega) | skip
  all_goals (first | (congr 2; omega) | omega | skip)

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

theorem encoderReset_wp :
    ProcWp CT EncoderReset.contract PT "heatshrink_encoder_reset" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderReset.contract, VoidSpec.toContract, EncoderReset.spec, void_pre] at hpre ⊢
  split at hpre
  · rename_i hse
    have blk : EncoderBlock γ hse := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    have hv : BV.val (BV.ofVal 64 2 <<< (BV.ofVal 64 8).toNat) = 512 := by decide
    have hn : BV.norm 8 0 = 0 := by decide
    simp only [heatshrink_encoder_reset, heatshrink_encoder_resetBody]
    wp_step
    wp_call
    case pre =>
      simp only [Memset.spec, calleeEntry_def, updLocal_glob, hv]
      refine ⟨⟨by decide, by decide⟩, by omega, by decide, ?_⟩
      simp only [encSize, memory] at fit ⊢; omega
    case post =>
      intro γ' h
      simp only [Memset.spec, updLocal_glob, calleeEntry_def, hv, hn, Int.reduceToNat] at h
      have hc := ex_cells_buf (encOf γ hse) hl.1
      have hc' := ex_cells_setbuf (encOf γ hse) (List.replicate 512 0) hl.1
      have hP : ((encOf γ hse).cells.take 523).length = 523 := by
        rw [List.length_take, enc_cells_length, hl.1, hl.2]; rfl
      have hm : writeBlock (memory γ) hse ((encOf γ hse).cells.take 523 ++ (encOf γ hse).buffer) =
          memory γ := by
        rw [← hc]; exact putEncMem_encOf blk
      have hg1 : γ' = putEnc γ hse { encOf γ hse with buffer := List.replicate 512 0 } := by
        have := ex_wb_suffix (m := memory γ) (P := (encOf γ hse).cells.take 523)
          (B := (encOf γ hse).buffer) (X := List.replicate 512 0) (b := hse)
          (by rw [List.length_replicate, hl.2])
          (by rw [hP, hl.2]; simp only [memory] at fit ⊢; omega) (by omega)
        rw [hP, hm] at this
        rw [h, putEnc, putEncMem, hc', ← this]; rfl
      have hlE : ({ encOf γ hse with buffer := List.replicate 512 0 }).index.length = 512 ∧
          ({ encOf γ hse with buffer := List.replicate 512 0 }).buffer.length = 512 :=
        ⟨hl.1, List.length_replicate⟩
      generalize hE0 : { encOf γ hse with buffer := List.replicate 512 0 } = E0 at hg1 hlE
      refine ex_sfs 0 0 hg1 blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_0 E0 0) ?_
      refine ex_sfs 7 0 rfl blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_7 _ 0) ?_
      refine ex_sfs 1 0 rfl blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_1 _ 0) ?_
      refine ex_sfs 6 0 rfl blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_6 _ 0) ?_
      refine ex_sfs 9 128 rfl blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_9 _ 128) ?_
      refine ex_sfs 8 0 rfl blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_8 _ 0) ?_
      refine ex_sfs 2 0 rfl blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_2 _ 0) ?_
      refine ex_sfs 4 0 rfl blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_4 _ 0) ?_
      refine ex_sf 5 0 rfl blk hlE (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_5 _ 0) ?_
      simp only [void_post_ok]
      subst hE0
      rfl
  · exact hpre.elim

end HS

theorem heatshrink_heatshrink_encoder_reset_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderReset.contract Heatshrink.Specs.library.table "heatshrink_encoder_reset" :=
  HS.encoderReset_wp
