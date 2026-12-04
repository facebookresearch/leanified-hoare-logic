set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem bvN_def (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal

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

/-- Writing the tail of a written block. -/
theorem writeBlock_writeBlock_tail {m cells X : List Int} {b : Int} (k : Nat)
    (hk : k + X.length = cells.length) (fit : b.toNat + cells.length ≤ m.length) (hb : 0 ≤ b) :
    writeBlock (writeBlock m b cells) (b + k) X = writeBlock m b (cells.take k ++ X) := by
  apply List.ext_getElem?
  intro i
  have e1 : (b + k).toNat = b.toNat + k := by omega
  have hwl : (writeBlock m b cells).length = m.length := writeBlock_length fit
  have prefixLength : min b.toNat m.length = b.toNat := by omega
  have p2 : min (b.toNat + k) (writeBlock m b cells).length = b.toNat + k := by omega
  simp only [writeBlock] at hwl p2 ⊢
  rw [e1]
  simp only [List.getElem?_append, List.length_append, List.length_take, List.getElem?_take,
    List.getElem?_drop, List.length_drop, prefixLength, p2, hwl]
  repeat' split
  all_goals first | rfl | omega | (congr 1; omega) | skip
  all_goals (simp_all; try omega)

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

theorem dec_len {g γ : GlobalState} {hsd : Int} {d : Dec} (hg : g = putDec γ hsd d)
    (blk : DecoderBlock γ hsd) (hl : d.input.length = 32 ∧ d.window.length = 256) :
    (g.arrs "mem").length = (memory γ).length := by
  rw [mem_of_glob hg, putDecMem, writeBlock_length]
  rw [dec_cells_length, hl.1, hl.2]; have := blk.2.2.2; rw [decSize] at this; simpa using this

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

theorem dec_set_0 (d : Dec) (v : Int) : { d with inputSize := v }.cells = d.cells.set 0 v := by
  simp [Dec.cells]

theorem dec_set_1 (d : Dec) (v : Int) : { d with inputIndex := v }.cells = d.cells.set 1 v := by
  simp [Dec.cells]

theorem dec_set_2 (d : Dec) (v : Int) : { d with outputCount := v }.cells = d.cells.set 2 v := by
  simp [Dec.cells]

theorem dec_set_3 (d : Dec) (v : Int) : { d with outputIndex := v }.cells = d.cells.set 3 v := by
  simp [Dec.cells]

theorem dec_set_4 (d : Dec) (v : Int) : { d with headIndex := v }.cells = d.cells.set 4 v := by
  simp [Dec.cells]

theorem dec_set_5 (d : Dec) (v : Int) : { d with state := v }.cells = d.cells.set 5 v := by
  simp [Dec.cells]

theorem dec_set_6 (d : Dec) (v : Int) : { d with currentByte := v }.cells = d.cells.set 6 v := by
  simp [Dec.cells]

theorem dec_set_7 (d : Dec) (v : Int) : { d with bitIndex := v }.cells = d.cells.set 7 v := by
  simp [Dec.cells]

open DecoderModel in
theorem decoderReset_wp : ProcWp CT DecoderReset.contract PT "heatshrink_decoder_reset" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [DecoderReset.contract, VoidSpec.toContract, DecoderReset.spec, void_pre] at hpre ⊢
  split at hpre
  · rename_i hsd
    have blk := hpre
    have hl0 : (decOf γ hsd).input.length = 32 ∧ (decOf γ hsd).window.length = 256 :=
      ⟨(decOf_lengths blk).1, (decOf_lengths blk).2.1⟩
    have h0 := blk.2.1
    have hfit : hsd.toNat + 296 ≤ (memory γ).length := by
      have := blk.2.2.2; rw [decSize] at this; simpa using this
    simp only [heatshrink_decoder_reset, heatshrink_decoder_resetBody]
    refine WpD.lassign_seq (v := 256) (by wp_eval) ?_
    refine WpD.lassign_seq (v := 32) (by wp_eval) ?_
    wp_call
    case pre =>
      show FitsSize 288 ∧ RegionValid γ (hsd + 8) 288
      exact ⟨⟨by decide, by decide⟩, by omega, by decide, by omega⟩
    case post =>
      intro γ1 hγ1
      simp only [Memset.spec] at hγ1
      obtain ⟨d1, hd1⟩ : ∃ d1 : Dec, d1 = { decOf γ hsd with input := List.replicate 32 0, window := List.replicate 256 0 } := ⟨_, rfl⟩
      have hl1 : d1.input.length = 32 ∧ d1.window.length = 256 := by
        rw [hd1]; exact ⟨List.length_replicate .., List.length_replicate ..⟩
      simp only [updLocal_glob, calleeEntry_def] at hγ1
      have hg1 : γ1 = putDec γ hsd d1 := by
        rw [hγ1, putDec, putDecMem]
        congr 1
        conv => lhs; rw [← putDecMem_decOf blk]
        rw [putDecMem, show (hsd + 8) = hsd + ((8 : Nat) : Int) by rfl,
          writeBlock_writeBlock_tail 8 (by rw [dec_cells_length, hl0.1, hl0.2, List.length_replicate]; rfl)
            (by rw [dec_cells_length, hl0.1, hl0.2]; omega) h0]
        congr 1
        rw [hd1]
        simp only [Dec.cells, List.append_assoc, List.cons_append, List.nil_append, List.take_succ_cons,
          List.take_zero]
        rw [List.replicate_append_replicate, bvN_def, Int.zero_emod]; rfl
      have hl1' := hl1
      obtain ⟨e0, he0⟩ : ∃ x : Dec, x = { d1 with state := 0 } := ⟨_, rfl⟩
      have hle0 : e0.input.length = 32 ∧ e0.window.length = 256 := by rw [he0]; exact hl1
      refine store_seq_g (i := hsd + 5) (v := 0) (by wp_eval) (by wp_eval) (by omega) (by lenb dec_len (d := d1) hg1 blk hl1)
        (dec_st (d := d1) (d' := e0) hg1 blk hl1 5 (by omega) (by omega) (by rw [he0]; exact dec_set_5 _ _)) ?_
      obtain ⟨e1, he1⟩ : ∃ x : Dec, x = { e0 with inputSize := 0 } := ⟨_, rfl⟩
      have hle1 : e1.input.length = 32 ∧ e1.window.length = 256 := by rw [he1]; exact hle0
      refine store_seq_g (i := hsd + 0) (v := 0) (by wp_eval) (by wp_eval) (by omega) (by lenb dec_len (d := e0) rfl blk hle0)
        (dec_st (d := e0) (d' := e1) rfl blk hle0 0 (by omega) (by omega) (by rw [he1]; exact dec_set_0 _ _)) ?_
      obtain ⟨e2, he2⟩ : ∃ x : Dec, x = { e1 with inputIndex := 0 } := ⟨_, rfl⟩
      have hle2 : e2.input.length = 32 ∧ e2.window.length = 256 := by rw [he2]; exact hle1
      refine store_seq_g (i := hsd + 1) (v := 0) (by wp_eval) (by wp_eval) (by omega) (by lenb dec_len (d := e1) rfl blk hle1)
        (dec_st (d := e1) (d' := e2) rfl blk hle1 1 (by omega) (by omega) (by rw [he2]; exact dec_set_1 _ _)) ?_
      obtain ⟨e3, he3⟩ : ∃ x : Dec, x = { e2 with bitIndex := 0 } := ⟨_, rfl⟩
      have hle3 : e3.input.length = 32 ∧ e3.window.length = 256 := by rw [he3]; exact hle2
      refine store_seq_g (i := hsd + 7) (v := 0) (by wp_eval) (by wp_eval) (by omega) (by lenb dec_len (d := e2) rfl blk hle2)
        (dec_st (d := e2) (d' := e3) rfl blk hle2 7 (by omega) (by omega) (by rw [he3]; exact dec_set_7 _ _)) ?_
      obtain ⟨e4, he4⟩ : ∃ x : Dec, x = { e3 with currentByte := 0 } := ⟨_, rfl⟩
      have hle4 : e4.input.length = 32 ∧ e4.window.length = 256 := by rw [he4]; exact hle3
      refine store_seq_g (i := hsd + 6) (v := 0) (by wp_eval) (by wp_eval) (by omega) (by lenb dec_len (d := e3) rfl blk hle3)
        (dec_st (d := e3) (d' := e4) rfl blk hle3 6 (by omega) (by omega) (by rw [he4]; exact dec_set_6 _ _)) ?_
      obtain ⟨e5, he5⟩ : ∃ x : Dec, x = { e4 with outputCount := 0 } := ⟨_, rfl⟩
      have hle5 : e5.input.length = 32 ∧ e5.window.length = 256 := by rw [he5]; exact hle4
      refine store_seq_g (i := hsd + 2) (v := 0) (by wp_eval) (by wp_eval) (by omega) (by lenb dec_len (d := e4) rfl blk hle4)
        (dec_st (d := e4) (d' := e5) rfl blk hle4 2 (by omega) (by omega) (by rw [he5]; exact dec_set_2 _ _)) ?_
      obtain ⟨e6, he6⟩ : ∃ x : Dec, x = { e5 with outputIndex := 0 } := ⟨_, rfl⟩
      have hle6 : e6.input.length = 32 ∧ e6.window.length = 256 := by rw [he6]; exact hle5
      refine store_seq_g (i := hsd + 3) (v := 0) (by wp_eval) (by wp_eval) (by omega) (by lenb dec_len (d := e5) rfl blk hle5)
        (dec_st (d := e5) (d' := e6) rfl blk hle5 3 (by omega) (by omega) (by rw [he6]; exact dec_set_3 _ _)) ?_
      obtain ⟨e7, he7⟩ : ∃ x : Dec, x = { e6 with headIndex := 0 } := ⟨_, rfl⟩
      have hle7 : e7.input.length = 32 ∧ e7.window.length = 256 := by rw [he7]; exact hle6
      refine store_g (i := hsd + 4) (v := 0) (by wp_eval) (by wp_eval) (by omega) (by lenb dec_len (d := e6) rfl blk hle6)
        (dec_st (d := e6) (d' := e7) rfl blk hle6 4 (by omega) (by omega) (by rw [he7]; exact dec_set_4 _ _)) ?_
      show putDec γ hsd e7 = putDec γ hsd Dec.zero
      rw [he7, he6, he5, he4, he3, he2, he1, he0, hd1]; rfl
  · exact hpre.elim

end HS

theorem heatshrink_heatshrink_decoder_reset_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.DecoderReset.contract Heatshrink.Specs.library.table "heatshrink_decoder_reset" :=
  HS.decoderReset_wp
