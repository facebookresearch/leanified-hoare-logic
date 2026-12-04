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

theorem bvR_eq (w : Nat) (a b : Int) :
    BV.relation w .eq a b = decide (a % 2 ^ w = b % 2 ^ w) := Lib.bvCmp_eq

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

/-- Writing inside a written block. -/
theorem writeBlock_writeBlock_inside {m cells X : List Int} {b : Int} (k : Nat)
    (hk : k + X.length ≤ cells.length) (fit : b.toNat + cells.length ≤ m.length) (hb : 0 ≤ b) :
    writeBlock (writeBlock m b cells) (b + k) X = writeBlock m b (writeBlock cells k X) := by
  apply List.ext_getElem?
  intro i
  have e1 : (b + k).toNat = b.toNat + k := by omega
  have hwl : (writeBlock m b cells).length = m.length := writeBlock_length fit
  have prefixLength : min b.toNat m.length = b.toNat := by omega
  have p2 : min (b.toNat + k) (writeBlock m b cells).length = b.toNat + k := by omega
  have p3 : min (k : Int).toNat cells.length = k := by omega
  simp only [writeBlock] at hwl p2 ⊢
  rw [e1]
  simp only [List.getElem?_append, List.length_append, List.length_take, List.getElem?_take,
    List.getElem?_drop, List.length_drop, prefixLength, p2, hwl, p3, Int.toNat_natCast]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega) | skip
  all_goals (simp_all; try omega)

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

/-- A length bound through the glob of a state built by updates. -/
macro "lenb " h:term : tactic =>
  `(tactic| first
    | omega
    | (rw [$h:term]; omega)
    | (simp only [LHL.WP.updLocal_glob]; rw [$h:term]; omega)
    | (simp only [LHL.WP.updLocal_glob, LHL.WP.calleeEntry_def]; rw [$h:term]; omega)
    | (simp only [LHL.WP.updLocal_glob, LHL.WP.calleeEntry_def] at *; rw [$h:term]; omega))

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

theorem dec_st {g γ : GlobalState} {hsd : Int} {d d' : Dec} (hg : g = putDec γ hsd d)
    (blk : DecoderBlock γ hsd) (hl : d.input.length = 32 ∧ d.window.length = 256)
    {i v : Int} (k : Nat) (hk : k < 296) (hi : i = hsd + k) (hc : d'.cells = d.cells.set k v) :
    ({ vars := g.vars, arrs := upd g.arrs "mem" ((g.arrs "mem").set i.toNat v) } : GlobalState) =
      putDec γ hsd d' := by
  have fit := blk.2.2.2; rw [decSize] at fit
  have h1 := glob_put (X := (g.arrs "mem").set i.toNat v) hg
  rw [h1, putDec, mem_of_glob hg, putDecMem, putDecMem, hc,
    writeBlock_set (by rw [dec_cells_length, hl.1, hl.2]; omega)
      (by rw [dec_cells_length, hl.1, hl.2]; simpa using fit)]
  congr 3; have := blk.2.1; omega

theorem dec_cell_0 (d : Dec) : d.cells[0]?.getD 0 = d.inputSize := by simp [Dec.cells]

theorem dec_cell_1 (d : Dec) : d.cells[1]?.getD 0 = d.inputIndex := by simp [Dec.cells]

theorem dec_cell_2 (d : Dec) : d.cells[2]?.getD 0 = d.outputCount := by simp [Dec.cells]

theorem dec_cell_3 (d : Dec) : d.cells[3]?.getD 0 = d.outputIndex := by simp [Dec.cells]

theorem dec_cell_4 (d : Dec) : d.cells[4]?.getD 0 = d.headIndex := by simp [Dec.cells]

theorem dec_cell_5 (d : Dec) : d.cells[5]?.getD 0 = d.state := by simp [Dec.cells]

theorem dec_cell_6 (d : Dec) : d.cells[6]?.getD 0 = d.currentByte := by simp [Dec.cells]

theorem dec_cell_7 (d : Dec) : d.cells[7]?.getD 0 = d.bitIndex := by simp [Dec.cells]

theorem dec_set_0 (d : Dec) (v : Int) : { d with inputSize := v }.cells = d.cells.set 0 v := by
  simp [Dec.cells]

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

theorem dec_cells_writeInput (d : Dec) (hi : d.input.length = 32) {isz : Int} {T : List Int}
    (h0 : 0 ≤ isz) (hT : isz.toNat + T.length ≤ 32) :
    writeBlock d.cells ((8 + isz.toNat : Nat) : Int) T = { d with input := writeBlock d.input isz T }.cells := by
  simp only [Dec.cells, writeBlock, Int.toNat_natCast]
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega),
    List.drop_append_of_le_length (by simp; omega)]
  simp only [List.take_append, List.drop_append, List.length_cons, List.length_nil]
  have h8 : 8 ≤ 8 + isz.toNat + T.length := by omega
  simp [show 8 + isz.toNat - 8 = isz.toNat by omega,
    show 8 + isz.toNat + T.length - 8 = isz.toNat + T.length by omega, List.take_of_length_le,
    List.drop_eq_nil_of_le, h8]

theorem region_take {γ : GlobalState} {src n m : Int} (h0 : 0 ≤ n) (hnm : n ≤ m) :
    region γ src n = (region γ src m).take n.toNat := by
  simp only [region, List.take_take]; congr 1; omega

open DecoderModel in
theorem decoderSink_wp : ProcWp CT DecoderSink.contract PT "heatshrink_decoder_sink" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [DecoderSink.contract, ReturnSpec.toContract, DecoderSink.spec, returning_pre] at hpre ⊢
  split at hpre
  · rename_i hsd inBuf size inputSize
    obtain ⟨⟨blk, hwf⟩, hib, his, ⟨hs0, hs1⟩, ⟨hib0, -, hibfit⟩, ⟨his0, -, hisfit⟩, hdis⟩ := hpre
    simp only [PairwiseDisjoint, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Disjoint, decSize] at hdis
    simp only [Int.toNat_one] at hisfit
    have hl0 : (decOf γ hsd).input.length = 32 ∧ (decOf γ hsd).window.length = 256 :=
      ⟨(decOf_lengths blk).1, (decOf_lengths blk).2.1⟩
    have hg0 : γ = putDec γ hsd (decOf γ hsd) := (putDec_decOf blk).symm
    have h0 := blk.2.1
    have h1 := blk.1
    have hfit : hsd.toNat + 296 ≤ (memory γ).length := by
      have := blk.2.2.2; rw [decSize] at this; simpa using this
    obtain ⟨hL, hf0, hf0', hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := dec_fields hg0 blk hl0
    obtain ⟨-, -, -, -, hi0, hi32, -⟩ := hwf
    simp only [heatshrink_decoder_sink, heatshrink_decoder_sinkBody]
    wp_if hg
    · exfalso; omega
    · refine WpD.skip_seq ?_
      refine WpD.lassign_seq (v := BV.binaryTotal 64 .sub 32 (decOf γ hsd).inputSize)
        (by wp_eval_omega [hf0, bvT_sub, hL]) ?_
      have hrem : BV.binaryTotal 64 .sub 32 (decOf γ hsd).inputSize = 32 - (decOf γ hsd).inputSize := by
        rw [bvT_sub]; exact Int.emod_eq_of_lt (by omega) (by simp only [Int.reducePow]; omega)
      rw [hrem]
      wp_if heq
      · refine WpD.seq_assoc ?_
        have hLm : (γ.arrs "mem").length = (memory γ).length := rfl
        refine store_seq_g (i := inputSize) (v := 0) (by wp_eval) (by wp_eval) (by omega)
          (by lenb hLm) (by exact glob_put (withMemory_self γ).symm) ?_
        refine retv_seq rfl ?_
        wp_eval at heq ⊢
        simp only [sink, bvR_eq, bvT_sub]
        rw [if_pos (by simp only [Int.reducePow, decide_eq_true_eq]; omega)]
        exact ⟨rfl, by rw [putDecMem_decOf blk]; rfl⟩
      · try wp_eval at heq
        refine WpD.skip_seq ?_
        have hult_iff : BV.relation 64 .ult (32 - (decOf γ hsd).inputSize) size =
            decide (32 - (decOf γ hsd).inputSize < size) := by
          rw [bvR_ult, Int.emod_eq_of_lt (by omega) (by simp only [Int.reducePow]; omega),
            Int.emod_eq_of_lt (by omega) (by simp only [Int.reducePow]; omega)]
        obtain ⟨n, hn⟩ : ∃ n : Int, n = if BV.relation 64 .ult (32 - (decOf γ hsd).inputSize) size
            then 32 - (decOf γ hsd).inputSize else size := ⟨_, rfl⟩
        have hnr : 0 ≤ n ∧ n ≤ size ∧ n ≤ 32 - (decOf γ hsd).inputSize := by
          rw [hn, hult_iff]; split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
        refine WpD.seq (fun τ => τ.glob = γ ∧ τ.loc "size" = n ∧ τ.loc "hsd" = hsd ∧
          τ.loc "in_buf" = inBuf ∧ τ.loc "input_size" = inputSize) ?_ ?_
        · wp_if hult
          · refine WpD.lassign (v := 32 - (decOf γ hsd).inputSize) (by wp_eval) ?_
            wp_eval
            rw [hn, if_pos (by rw [hult_iff]; simp only [decide_eq_true_eq]; omega)]
          · refine WpD.skip ?_
            wp_eval
            rw [hn, if_neg (by rw [hult_iff]; simp only [decide_eq_true_eq]; omega)]
        · rintro τ ⟨hτg, hτs, hτh, hτi, hτo⟩
          have hτm : (τ.glob.arrs "mem")[(hsd + 0).toNat]?.getD 0 = (decOf γ hsd).inputSize := by
            rw [hτg]; exact hf0
          have hτL : (τ.glob.arrs "mem").length = (memory γ).length := by rw [hτg]; rfl
          have hn32 : (decOf γ hsd).inputSize.toNat + n.toNat ≤ 32 := by omega
          refine WpD.seq_wp (WpD.call_void (vs := [hsd + 8 + (decOf γ hsd).inputSize, inBuf, n]) rfl
            (by wp_eval_omega [hτh, hτi, hτs, hτm, hτL]) rfl rfl ?_ ?_)
          · show Memcpy.spec.pre _ τ.glob
            rw [hτg]
            refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by
              unfold Disjoint; omega⟩
          · intro γ1 hγ1
            simp only [Memcpy.spec, hτg] at hγ1
            obtain ⟨d1, hd1⟩ : ∃ d1 : Dec, d1 = { decOf γ hsd with input := writeBlock (decOf γ hsd).input (decOf γ hsd).inputSize ((region γ inBuf n).map (BV.norm 8)) } := ⟨_, rfl⟩
            have hTl : ((region γ inBuf n).map (BV.norm 8)).length = n.toNat := by
              rw [List.length_map, region_length ⟨by omega, by omega, by omega⟩]
            have hl1 : d1.input.length = 32 ∧ d1.window.length = 256 := by
              rw [hd1]; refine ⟨?_, hl0.2⟩
              show (writeBlock _ _ _).length = 32
              rw [writeBlock_length (by rw [hTl, hl0.1]; omega), hl0.1]
            have hg1 : γ1 = putDec γ hsd d1 := by
              rw [hγ1, putDec, putDecMem]
              congr 1
              conv => lhs; rw [← putDecMem_decOf blk]
              rw [putDecMem, show hsd + 8 + (decOf γ hsd).inputSize =
                  hsd + ((8 + (decOf γ hsd).inputSize.toNat : Nat) : Int) by omega,
                writeBlock_writeBlock_inside _ (by rw [hTl, dec_cells_length, hl0.1, hl0.2]; omega)
                  (by rw [dec_cells_length, hl0.1, hl0.2]; omega) h0,
                dec_cells_writeInput _ hl0.1 hi0 (by rw [hTl]; omega), hd1]
            show WpD PT CT _ _ { glob := γ1, loc := τ.loc }
            rw [hg1]
            obtain ⟨hL1, c0, c0', c1, c2, c3, c4, c5, c6, c7⟩ := dec_fields (d := d1) rfl blk hl1
            have hc0 : d1.inputSize = (decOf γ hsd).inputSize := by rw [hd1]
            refine store_seq_g (i := hsd + 0) (v := BV.binaryTotal 16 .add (decOf γ hsd).inputSize n)
              (by wp_eval [hτh]) (by wp_eval_omega [hτh, hτs, c0, hc0, hL1, bvT_add]) (by omega)
              (by lenb hL1)
              (dec_st (d := d1) (d' := { d1 with inputSize := BV.binaryTotal 16 .add (decOf γ hsd).inputSize n })
                rfl blk hl1 0 (by omega) (by omega) (dec_set_0 _ _)) ?_
            have hL2 := dec_len (g := putDec γ hsd { d1 with inputSize := BV.binaryTotal 16 .add (decOf γ hsd).inputSize n }) rfl blk hl1
            refine store_seq_g (i := inputSize) (v := n) (by wp_eval [hτo]) (by wp_eval [hτs]) (by omega)
              (by lenb hL2) (by exact glob_put rfl) ?_
            refine WpD.retv rfl ?_
            wp_eval
            have heqf : BV.relation 64 .eq (32 - (decOf γ hsd).inputSize) 0 = false := by
              rw [bvR_eq]; simp only [Int.reducePow, decide_eq_false_iff_not]; omega
            simp only [sink, hrem, heqf, Bool.false_eq_true, if_false, ← hn]
            refine ⟨rfl, ?_⟩
            rw [region_take (m := size) (by omega) (by omega)] at hd1
            rw [hd1]; rfl
  · exact hpre.elim

end HS

theorem heatshrink_heatshrink_decoder_sink_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.DecoderSink.contract Heatshrink.Specs.library.table "heatshrink_decoder_sink" :=
  HS.decoderSink_wp
