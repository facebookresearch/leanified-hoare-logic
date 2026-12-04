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

theorem dec_rd_out {g γ : GlobalState} {hsd : Int} {d : Dec} (hg : g = putDec γ hsd d)
    (blk : DecoderBlock γ hsd) (hl : d.input.length = 32 ∧ d.window.length = 256)
    (a : Nat) (ha : a < hsd.toNat ∨ hsd.toNat + 296 ≤ a) :
    (g.arrs "mem")[a]?.getD 0 = (memory γ)[a]?.getD 0 := by
  have fit := blk.2.2.2; rw [decSize] at fit
  rw [mem_of_glob hg, putDecMem]
  exact getD_writeBlock_outside (by rw [dec_cells_length, hl.1, hl.2]; simpa using fit)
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

theorem dec_set_4 (d : Dec) (v : Int) : { d with headIndex := v }.cells = d.cells.set 4 v := by
  simp [Dec.cells]

theorem dec_set_window (d : Dec) (hi : d.input.length = 32) (j : Nat) (hj : j < d.window.length)
    (v : Int) : { d with window := d.window.set j v }.cells = d.cells.set (40 + j) v := by
  simp only [Dec.cells, List.append_assoc]
  rw [List.set_append_right _ _ (by simp; omega), List.set_append_right _ _ (by simp; omega)]
  simp [hi]; congr 2; omega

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
theorem loadByte_lengths (d : Dec) : (loadByte d).input = d.input ∧ (loadByte d).window = d.window := by
  simp only [loadByte]; split <;> exact ⟨rfl, rfl⟩

open DecoderModel in
theorem loadByte_io (d : Dec) : (loadByte d).input = d.input ∧ (loadByte d).window = d.window :=
  loadByte_lengths d

open DecoderModel in
theorem getBitsLoop_io : ∀ (n : Nat) (acc : Int) (d : Dec),
    (getBitsLoop n acc d).2.input = d.input ∧ (getBitsLoop n acc d).2.window = d.window
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, acc, d => by
      simp only [getBitsLoop]
      split
      · exact ⟨rfl, rfl⟩
      · have h := getBitsLoop_io n
        split
        · rw [(h _ _).1, (h _ _).2]; exact loadByte_io d
        · rw [(h _ _).1, (h _ _).2]; exact ⟨rfl, rfl⟩

open DecoderModel in
theorem getBits_io (d : Dec) (c : Int) :
    (getBits d c).2.input = d.input ∧ (getBits d c).2.window = d.window := by
  simp only [getBits]
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact getBitsLoop_io _ _ _

theorem and255_lt (x : Int) : (((x % 4294967296).toNat &&& 255 : Nat) : Int) < 256 := by
  have := Nat.and_le_right (n := (x % 4294967296).toNat) (m := 255); omega

theorem cell_putDec_out {γ : GlobalState} {hsd : Int} {d : Dec} (blk : DecoderBlock γ hsd)
    (hl : d.input.length = 32 ∧ d.window.length = 256) {a : Int} (ha0 : 0 ≤ a)
    (ha : a + 1 ≤ hsd ∨ hsd + 296 ≤ a) : cell (putDec γ hsd d) a = cell γ a := by
  simp only [cell, List.getD_eq_getElem?_getD]
  have := blk.2.1
  have := dec_rd_out (g := putDec γ hsd d) rfl blk hl a.toNat (by omega)
  simpa [memory] using this

theorem memory_putDec (γ : GlobalState) (hsd : Int) (d : Dec) :
    memory (putDec γ hsd d) = putDecMem (memory γ) hsd d := memory_withMemory _ _

theorem putDec_length {γ : GlobalState} {hsd : Int} {d : Dec} (blk : DecoderBlock γ hsd)
    (hl : d.input.length = 32 ∧ d.window.length = 256) :
    (memory (putDec γ hsd d)).length = (memory γ).length := by
  exact dec_len (g := putDec γ hsd d) rfl blk hl

open DecoderModel in
theorem decoderStYieldLiteral_wp :
    ProcWp CT DecoderStYieldLiteral.contract PT "decoder_st_yield_literal" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [DecoderStYieldLiteral.contract, ReturnSpec.toContract, DecoderStYieldLiteral.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hsd buf bufSize outputSize
    obtain ⟨⟨blk, hwf⟩, ⟨⟨hb0, hbs0, hbfit⟩, ⟨ho0, -, hofit⟩, ⟨hbs, hbs'⟩, hdis⟩, hc0, hcb⟩ := hpre
    simp only [PairwiseDisjoint, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Disjoint, decSize] at hdis
    have hl0 : (decOf γ hsd).input.length = 32 ∧ (decOf γ hsd).window.length = 256 :=
      ⟨(decOf_lengths blk).1, (decOf_lengths blk).2.1⟩
    have hg0 : γ = putDec γ hsd (decOf γ hsd) := (putDec_decOf blk).symm
    have h0 := blk.2.1
    have hfit : hsd.toNat + 296 ≤ (memory γ).length := by
      have := blk.2.2.2; rw [decSize] at this; simpa using this
    simp only [Int.toNat_one] at hofit
    have hco : (γ.arrs "mem")[outputSize.toNat]?.getD 0 = cell γ outputSize := by
      simp [cell, memory]
    simp only [decoder_st_yield_literal, decoder_st_yield_literalBody]
    wp_if hult
    · simp only [hco] at hult
      wp_call
      case pre => exact ⟨blk, hwf⟩
      case post =>
        intro v γ' hpost
        simp only [DecoderGetBits.spec, calleeEntry_def, updLocal_glob] at hpost
        obtain ⟨hv, hγ'⟩ := hpost
        have hio := getBits_io (decOf γ hsd) 8
        rcases hp : getBits (decOf γ hsd) 8 with ⟨bits, d1⟩
        rw [hp] at hv hγ' hio
        simp only at hv hγ' hio
        have hl1 : d1.input.length = 32 ∧ d1.window.length = 256 := by
          rw [hio.1, hio.2]; exact hl0
        wp_if h1
        · refine retv_seq rfl ?_
          wp_eval at h1 ⊢
          simp only [stYieldLiteral, hp, ← hv, h1, NO_BITS, bvR_ult, decide_eq_true_eq]
          rw [if_pos (by omega)]
          simp only [ite_true]
          refine ⟨rfl, ?_⟩
          rw [hγ']; rfl
        · try wp_eval at h1
          refine WpD.skip_seq ?_
          obtain ⟨hL1, c0, c0', c1, c2, c3, c4, c5, c6, c7⟩ := dec_fields hγ' blk hl1
          have hγ'l : (γ'.arrs "mem").length = (memory γ).length := hL1
          have hmask : ((2 : Int) ^ 8 - 1) % 4294967296 % 65536 = 255 := by decide
          refine WpD.lassign_seq (v := 255) (by wp_eval) ?_
          refine WpD.lassign_seq (v := BV.norm 8 (BV.binaryTotal 16 .and v 255)) (by wp_eval [bvT_and, bvN_def]) ?_
          refine WpD.lassign_seq (v := BV.binaryTotal 32 .and d1.headIndex 255)
            (by wp_eval_omega [c4, bvT_and, hγ'l]) ?_
          obtain ⟨da, hda⟩ : ∃ da : Dec, da = { d1 with headIndex := BV.binaryTotal 16 .add d1.headIndex 1 } := ⟨_, rfl⟩
          have hla : da.input.length = 32 ∧ da.window.length = 256 := by rw [hda]; exact hl1
          refine store_seq_g (i := hsd + 4) (v := BV.binaryTotal 16 .add d1.headIndex 1) (by wp_eval)
            (by wp_eval_omega [c4, bvT_add, hγ'l]) (by omega)
            (by lenb hL1)
            (dec_st (d' := da) hγ' blk hl1 4 (by omega) rfl (by rw [hda]; exact dec_set_4 _ _)) ?_
          have hslot := and255_lt d1.headIndex
          have hslot' : 0 ≤ BV.binaryTotal 32 .and d1.headIndex 255 ∧ BV.binaryTotal 32 .and d1.headIndex 255 < 256 := by
            rw [bvT_and]; simp only [Int.reducePow]; exact ⟨by omega, hslot⟩
          obtain ⟨db, hdb⟩ : ∃ db : Dec, db = { da with window := da.window.set (BV.binaryTotal 32 .and d1.headIndex 255).toNat (BV.norm 8 (BV.binaryTotal 16 .and v 255)) } := ⟨_, rfl⟩
          have hlb : db.input.length = 32 ∧ db.window.length = 256 := by rw [hdb]; simpa using hla
          refine store_seq_g (i := hsd + 40 + BV.binaryTotal 32 .and d1.headIndex 255)
            (v := BV.norm 8 (BV.binaryTotal 16 .and v 255)) (by wp_eval) (by wp_eval) (by omega)
            (by lenb dec_len (d := da) rfl blk hla)
            (dec_st (d := da) (d' := db) rfl blk hla (40 + (BV.binaryTotal 32 .and d1.headIndex 255).toNat)
              (by omega) (by omega) (by rw [hdb]; exact dec_set_window _ hla.1 _ (by omega) _)) ?_
          have hcell : cell (putDec γ hsd db) outputSize = cell γ outputSize :=
            cell_putDec_out blk hlb ho0 (by omega)
          have hlenb := putDec_length blk hlb
          wp_call
          case pre =>
            simp only [DecoderPushByte.spec]
            refine ⟨⟨ho0, by omega, ?_⟩, ?_, ?_, by omega, ?_⟩
            · show outputSize.toNat + Int.toNat 1 ≤ (memory (putDec γ hsd db)).length
              rw [hlenb]; simpa using hofit
            · show 0 ≤ cell (putDec γ hsd db) outputSize; omega
            · show 0 ≤ buf + cell (putDec γ hsd db) outputSize; omega
            · show (buf + cell (putDec γ hsd db) outputSize).toNat + Int.toNat 1 ≤ (memory (putDec γ hsd db)).length
              rw [hlenb, hcell]
              simp only [Int.emod_eq_of_lt (b := 18446744073709551616) hc0 (by omega), Int.emod_eq_of_lt (b := 18446744073709551616) hbs (by omega)] at hult
              omega
          case post =>
            intro γ3 hγ3
            simp only [DecoderPushByte.spec] at hγ3
            refine WpD.retv rfl ?_
            wp_eval
            simp only [stYieldLiteral, hp, ← hv, NO_BITS, bvR_ult, decide_eq_true_eq]
            rw [if_pos (by omega), if_neg (by omega)]
            refine ⟨rfl, ?_⟩
            show γ3 = _
            rw [hγ3, memory_putDec, putDec, withMemory_withMemory]
            simp only [decoderOutputMemory, emitBytes, hdb, hda]
    · refine WpD.retv rfl ?_
      simp only [hco] at hult
      wp_eval
      simp only [stYieldLiteral, bvR_ult, decide_eq_true_eq]
      rw [if_neg (by omega)]
      exact ⟨rfl, by simp only [decoderOutputMemory, emitBytes, putDecMem_decOf blk, withMemory_self]⟩
    · have hLg : (γ.arrs "mem").length = (memory γ).length := rfl
      omega
  · exact hpre.elim

end HS

theorem heatshrink_decoder_st_yield_literal_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.DecoderStYieldLiteral.contract Heatshrink.Specs.library.table "decoder_st_yield_literal" :=
  HS.decoderStYieldLiteral_wp
