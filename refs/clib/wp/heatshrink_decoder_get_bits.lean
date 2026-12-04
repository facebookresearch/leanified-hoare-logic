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

theorem store_g {F : ProcTable} {Γ : Contracts} {σ : State} {idx val : Expr}
    {Q : Exit → Prop} {i v : Int} {g' : GlobalState}
    (hi : evalExpr idx σ = .ok i) (hv : evalExpr val σ = .ok v) (h0 : 0 ≤ i)
    (hlt : i.toNat < (σ.glob.arrs "mem").length)
    (hg' : ({ vars := σ.glob.vars, arrs := upd σ.glob.arrs "mem" ((σ.glob.arrs "mem").set i.toNat v) } :
      GlobalState) = g')
    (k : Q (.ok ⟨g', σ.loc⟩)) : WpD F Γ (.store "mem" idx val) Q σ := by
  refine WpD.store hi hv h0 hlt ?_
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

theorem dec_cell_input (d : Dec) (j : Nat) (hj : j < d.input.length) :
    d.cells[8 + j]?.getD 0 = d.input[j]?.getD 0 := by
  simp only [Dec.cells, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
  simp

theorem dec_set_0 (d : Dec) (v : Int) : { d with inputSize := v }.cells = d.cells.set 0 v := by
  simp [Dec.cells]

theorem dec_set_1 (d : Dec) (v : Int) : { d with inputIndex := v }.cells = d.cells.set 1 v := by
  simp [Dec.cells]

theorem dec_set_6 (d : Dec) (v : Int) : { d with currentByte := v }.cells = d.cells.set 6 v := by
  simp [Dec.cells]

theorem dec_set_7 (d : Dec) (v : Int) : { d with bitIndex := v }.cells = d.cells.set 7 v := by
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

theorem dec_rd_input {g γ : GlobalState} {hsd : Int} {d : Dec} (hg : g = putDec γ hsd d)
    (blk : DecoderBlock γ hsd) (hl : d.input.length = 32 ∧ d.window.length = 256)
    {j : Int} (hj0 : 0 ≤ j) (hj : j < 32) :
    (g.arrs "mem")[(hsd + 8 + j).toNat]?.getD 0 = d.input[j.toNat]?.getD 0 := by
  have := dec_rd hg blk hl (8 + j.toNat) (by omega)
  rw [show hsd + ((8 + j.toNat : Nat) : Int) = hsd + 8 + j by omega,
    dec_cell_input d j.toNat (by omega)] at this
  exact this

open DecoderModel in
/-- The shape of the input fields that `get_bits` relies on. -/
def GbIdx (d : Dec) : Prop :=
  0 ≤ d.inputSize ∧ d.inputSize ≤ 32 ∧ (d.inputSize = 0 → d.inputIndex = 0) ∧
    (d.inputSize ≠ 0 → 0 ≤ d.inputIndex ∧ d.inputIndex < d.inputSize)

theorem gbIdx_of_wf {d : Dec} (h : DecWf d) : GbIdx d := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4, _⟩ := h
  exact ⟨h1, h2, h3, h4⟩

open DecoderModel in
theorem loadByte_idx {d : Dec} (h : GbIdx d) (hne : d.inputSize ≠ 0) : GbIdx (loadByte d) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ := h4 hne
  simp only [loadByte, bvT_add]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  split <;> simp_all [GbIdx] <;> omega

open DecoderModel in
theorem loadByte_lengths (d : Dec) : (loadByte d).input = d.input ∧ (loadByte d).window = d.window := by
  simp only [loadByte]; split <;> exact ⟨rfl, rfl⟩

open DecoderModel in
theorem getBits_wp : ProcWp CT DecoderGetBits.contract PT "decoder_get_bits" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [DecoderGetBits.contract, ReturnSpec.toContract, DecoderGetBits.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hsd count
    obtain ⟨blk, hwf⟩ := hpre
    have hl0 : (decOf γ hsd).input.length = 32 ∧ (decOf γ hsd).window.length = 256 :=
      ⟨(decOf_lengths blk).1, (decOf_lengths blk).2.1⟩
    have hg0 : γ = putDec γ hsd (decOf γ hsd) := (putDec_decOf blk).symm
    have h0 := blk.2.1
    have hfit : hsd.toNat + 296 ≤ (memory γ).length := by
      have := blk.2.2.2; rw [decSize] at this; simpa using this
    simp only [decoder_get_bits, decoder_get_bitsBody]
    obtain ⟨hL, hf0, hf0', hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := dec_fields hg0 blk hl0
    wp_steps
    wp_if hc15
    · refine retv_seq rfl ?_
      wp_eval
      simp only [getBits, if_pos (show 15 < count by omega)]
      exact ⟨rfl, hg0⟩
    wp_steps
    -- the early check, then the loop from the same state
    refine WpD.seq (fun (τ : State) => τ.glob = γ ∧ τ.loc = ((((({ glob := γ, loc := fun _ => 0 } : State).updLocal
        "count" count).updLocal "hsd" hsd).updLocal "accumulator" 0).updLocal "i" 0).loc ∧
        getBits (decOf γ hsd) count = getBitsLoop count.toNat 0 (decOf γ hsd)) ?_ ?_
    · wp_if hz
      · simp only [hf0] at hz
        wp_if hlow
        · refine WpD.retv rfl ?_
          wp_eval
          simp only [getBits, if_neg (show ¬ 15 < count by omega)]
          simp only [hf7] at hlow
          rw [if_pos ⟨hz.2, by rw [bvT_shl]; simp only [Int.reducePow]; omega⟩]
          exact ⟨rfl, hg0⟩
        · refine WpD.skip ?_
          wp_eval
          simp only [hf7] at hlow
          simp only [getBits, if_neg (show ¬ 15 < count by omega)]
          rw [if_neg (by rw [bvT_shl]; simp only [Int.reducePow]; omega)]
        · first | omega | (wp_eval; omega)
      · refine WpD.skip ?_
        wp_eval
        simp only [hf0] at hz
        simp only [getBits, if_neg (show ¬ 15 < count by omega)]
        rw [if_neg (by omega)]
      · first | omega | (wp_eval; omega)
    rintro σ ⟨hσg, hσl, hgb⟩
    wp_while_framed (fun τ => ∃ d : Dec, τ.glob = putDec γ hsd d ∧ GbIdx d ∧
      (d.input.length = 32 ∧ d.window.length = 256) ∧ 0 ≤ τ.loc "i" ∧
      (τ.loc "i" ≤ count ∨ τ.loc "i" = 0) ∧
      getBitsLoop (count.toNat - (τ.loc "i").toNat) (τ.loc "accumulator") d = getBits (decOf γ hsd) count)
    case init =>
      refine ⟨decOf γ hsd, by rw [hσg]; exact hg0, gbIdx_of_wf hwf, hl0, ?_⟩
      rw [hσl]; wp_eval; simpa using hgb.symm
    case guard => intro τ _ _; exact ⟨_, rfl⟩
    case body =>
      intro τ ⟨d, hg, hidx, hl, hi0, hic, heq⟩ hA hb
      have hh : τ.loc "hsd" = hsd := by have := hA.loc "hsd" rfl; rw [hσl] at this; wp_eval at this; exact this
      have hc : τ.loc "count" = count := by have := hA.loc "count" rfl; rw [hσl] at this; wp_eval at this; exact this
      wp_eval [hc] at hb
      obtain ⟨k, hk⟩ : ∃ k, count.toNat - (τ.loc "i").toNat = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      rw [hk] at heq
      obtain ⟨hL', g0, g0', g1, g2, g3, g4, g5, g6, g7⟩ := dec_fields hg blk hl
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hidx
      refine WpD.seq (fun τ' : State => τ'.loc = τ.loc ∧
        τ'.glob = putDec γ hsd (if d.bitIndex = 0 then loadByte d else d) ∧
        ¬(d.bitIndex = 0 ∧ d.inputSize = 0)) ?_ ?_
      · wp_if hb7
        · simp only [hh, g7] at hb7
          wp_if hb0
          · simp only [hh, g0] at hb0
            refine retv_seq rfl ?_
            wp_eval
            simp only [getBitsLoop, if_pos (show d.bitIndex = 0 ∧ d.inputSize = 0 from ⟨hb7.2, hb0.2⟩)] at heq
            rw [← heq]; exact ⟨rfl, hg⟩
          · simp only [hh, g0] at hb0
            have hne : d.inputSize ≠ 0 := hb0.2
            obtain ⟨hi1, hi2⟩ := hx4 hne
            have hread : (τ.glob.arrs "mem")[(hsd + 8 + d.inputIndex).toNat]?.getD 0 =
                d.input[d.inputIndex.toNat]?.getD 0 := dec_rd_input hg blk hl hi1 (by omega)
            wp_steps
            obtain ⟨da, hda⟩ : ∃ da : Dec, da = { d with currentByte := BV.norm 8 (d.input.getD d.inputIndex.toNat 0) } := ⟨_, rfl⟩
            have hla : da.input.length = 32 ∧ da.window.length = 256 := by rw [hda]; exact hl
            refine store_seq_g (i := hsd + 6) (v := BV.norm 8 (d.input.getD d.inputIndex.toNat 0))
              (by wp_eval [hh]) (by wp_eval_omega [hh, g1, hread, bvN_def]) (by omega) (by lenb hL')
              (dec_st (d' := da) hg blk hl 6 (by omega) rfl (by rw [hda]; exact dec_set_6 d _)) ?_
            obtain ⟨hLa, a0, a0', a1, a2, a3, a4, a5, a6, a7⟩ := dec_fields (d := da) rfl blk hla
            obtain ⟨db, hdb⟩ : ∃ db : Dec, db = { da with inputIndex := BV.binaryTotal 16 .add d.inputIndex 1 } := ⟨_, rfl⟩
            have hlb : db.input.length = 32 ∧ db.window.length = 256 := by rw [hdb]; exact hla
            have ha1 : da.inputIndex = d.inputIndex := by rw [hda]
            have ha0 : da.inputSize = d.inputSize := by rw [hda]
            refine store_seq_g (i := hsd + 1) (v := BV.binaryTotal 16 .add d.inputIndex 1)
              (by wp_eval [hh]) (by wp_eval [hh, a1, ha1, bvT_add, hLa]; omega) (by omega)
              (by simp only; rw [hLa]; omega)
              (dec_st (d := da) (d' := db) rfl blk hla 1 (by omega) rfl (by rw [hdb]; exact dec_set_1 _ _)) ?_
            obtain ⟨hLb, b0, b0', b1, b2, b3, b4, b5, b6, b7⟩ := dec_fields (d := db) rfl blk hlb
            have hb1 : db.inputIndex = BV.binaryTotal 16 .add d.inputIndex 1 := by rw [hdb]
            have hb0 : db.inputSize = d.inputSize := by rw [hdb, ha0]
            wp_if hq
            · simp only [hh, b1, b0, hb1, hb0] at hq
              obtain ⟨dc, hdc⟩ : ∃ dc : Dec, dc = { db with inputIndex := 0 } := ⟨_, rfl⟩
              have hlc : dc.input.length = 32 ∧ dc.window.length = 256 := by rw [hdc]; exact hlb
              refine WpD.seq_assoc ?_
              refine store_seq_g (i := hsd + 1) (v := 0)
                (by wp_eval [hh]) rfl (by omega) (by simp only; rw [hLb]; omega)
                (dec_st (d := db) (d' := dc) rfl blk hlb 1 (by omega) rfl (by rw [hdc]; exact dec_set_1 _ _)) ?_
              obtain ⟨dd, hdd⟩ : ∃ dd : Dec, dd = { dc with inputSize := 0 } := ⟨_, rfl⟩
              have hld : dd.input.length = 32 ∧ dd.window.length = 256 := by rw [hdd]; exact hlc
              refine store_seq_g (i := hsd + 0) (v := 0)
                (by wp_eval [hh]) rfl (by omega) (by simp only; rw [dec_len (d := dc) rfl blk hlc]; omega)
                (dec_st (d := dc) (d' := dd) rfl blk hlc 0 (by omega) rfl (by rw [hdd]; exact dec_set_0 _ _)) ?_
              refine store_g (i := hsd + 7) (v := 128)
                (by wp_eval [hh]) rfl (by omega) (by simp only; rw [dec_len (d := dd) rfl blk hld]; omega)
                (dec_st (d := dd) (d' := { dd with bitIndex := 128 }) rfl blk hld 7 (by omega) rfl (dec_set_7 _ _)) ?_
              refine ⟨rfl, ?_, fun h => hne h.2⟩
              simp only [if_pos hb7.2, loadByte, if_pos hq.2.2, hdd, hdc, hdb, hda]
            · simp only [hh, b1, b0, hb1, hb0] at hq
              refine WpD.skip_seq ?_
              refine store_g (i := hsd + 7) (v := 128)
                (by wp_eval [hh]) rfl (by omega) (by lenb hLb)
                (dec_st (d := db) (d' := { db with bitIndex := 128 }) rfl blk hlb 7 (by omega) rfl (dec_set_7 _ _)) ?_
              refine ⟨rfl, ?_, fun h => hne h.2⟩
              simp only [if_pos hb7.2, loadByte, if_neg hq.2.2, hdb, hda]
            · first | omega | (wp_eval; omega)
          · first | omega | (wp_eval; omega)
        · simp only [hh, g7] at hb7
          refine WpD.skip ?_
          exact ⟨rfl, by rw [if_neg hb7.2]; exact hg, fun h => hb7.2 h.1⟩
        · first | omega | (wp_eval; omega)
      · rintro τ' ⟨hl', hg', hnot⟩
        simp only [getBitsLoop, if_neg hnot] at heq
        have hl1 : (if d.bitIndex = 0 then loadByte d else d).input.length = 32 ∧
            (if d.bitIndex = 0 then loadByte d else d).window.length = 256 := by
          split
          · rw [(loadByte_lengths d).1, (loadByte_lengths d).2]; exact hl
          · exact hl
        have hidx1 : GbIdx (if d.bitIndex = 0 then loadByte d else d) := by
          split
          · exact loadByte_idx ⟨hx1, hx2, hx3, hx4⟩ (fun h => hnot ⟨by assumption, h⟩)
          · exact ⟨hx1, hx2, hx3, hx4⟩
        generalize (if d.bitIndex = 0 then loadByte d else d) = d1 at hl1 hidx1 hg' heq
        obtain ⟨hL1, c0, c0', c1, c2, c3, c4, c5, c6, c7⟩ := dec_fields hg' blk hl1
        have hh' : τ'.loc "hsd" = hsd := by rw [hl']; exact hh
        refine WpD.lassign_seq (v := BV.binaryTotal 16 .shl (τ.loc "accumulator") 1)
          (by wp_eval [hl', bvT_shl]) ?_
        wp_if hand
        · simp only [hh', c6, c7] at hand
          refine WpD.lassign_seq (v := BV.binaryTotal 16 .or (BV.binaryTotal 16 .shl (τ.loc "accumulator") 1) 1)
            (by wp_eval [bvT_or]) ?_
          refine store_seq_g (i := hsd + 7) (v := BV.binaryTotal 8 .lshr d1.bitIndex 1)
            (by wp_eval [hh']) (by wp_eval [hh', c7, bvT_lshr]; exact ⟨by omega, by omega⟩) (by omega)
            (by lenb hL1)
            (dec_st (by rw [updLocal_glob, updLocal_glob]; exact hg') blk hl1 7 (by omega) rfl (dec_set_7 _ _)) ?_
          refine WpD.lassign (v := τ.loc "i" + 1) (by wp_eval [hl']) ?_
          refine ⟨_, rfl, hidx1, hl1, ?_⟩
          wp_eval
          rw [if_pos (by rw [bvT_and]; simp only [Int.reducePow]; exact hand.2.2)] at heq
          refine ⟨by omega, by omega, ?_⟩
          rw [show count.toNat - (τ.loc "i" + 1).toNat = k by omega]; exact heq
        · simp only [hh', c6, c7] at hand
          refine WpD.skip_seq ?_
          refine store_seq_g (i := hsd + 7) (v := BV.binaryTotal 8 .lshr d1.bitIndex 1)
            (by wp_eval [hh']) (by wp_eval [hh', c7, bvT_lshr]; exact ⟨by omega, by omega⟩) (by omega)
            (by rw [updLocal_glob, hL1]; omega)
            (dec_st (by rw [updLocal_glob]; exact hg') blk hl1 7 (by omega) rfl (dec_set_7 _ _)) ?_
          refine WpD.lassign (v := τ.loc "i" + 1) (by wp_eval [hl']) ?_
          refine ⟨_, rfl, hidx1, hl1, ?_⟩
          wp_eval
          rw [if_neg (by rw [bvT_and]; simp only [Int.reducePow]; exact fun h => h hand.2.2)] at heq
          refine ⟨by omega, by omega, ?_⟩
          rw [show count.toNat - (τ.loc "i" + 1).toNat = k by omega]; exact heq
        · first | omega | (wp_eval; omega)
    case exit =>
      intro τ ⟨d, hg, hidx, hl, hi0, hic, heq⟩ hA hb
      have hc : τ.loc "count" = count := by have := hA.loc "count" rfl; rw [hσl] at this; wp_eval at this; exact this
      wp_eval [hc] at hb
      rw [show count.toNat - (τ.loc "i").toNat = 0 by omega] at heq
      simp only [getBitsLoop] at heq
      refine WpD.retv rfl ?_
      wp_eval
      rw [← heq]; exact ⟨rfl, hg⟩
  · exact hpre.elim

end HS

theorem heatshrink_decoder_get_bits_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.DecoderGetBits.contract Heatshrink.Specs.library.table "decoder_get_bits" :=
  HS.getBits_wp
