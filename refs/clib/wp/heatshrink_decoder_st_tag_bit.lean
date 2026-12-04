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

theorem dec_set_3 (d : Dec) (v : Int) : { d with outputIndex := v }.cells = d.cells.set 3 v := by
  simp [Dec.cells]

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

open DecoderModel in
theorem decoderStTagBit_wp : ProcWp CT DecoderStTagBit.contract PT "decoder_st_tag_bit" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [DecoderStTagBit.contract, ReturnSpec.toContract, DecoderStTagBit.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hsd
    obtain ⟨blk, hwf⟩ := hpre
    simp only [decoder_st_tag_bit, decoder_st_tag_bitBody]
    wp_call
    case pre => exact ⟨blk, hwf⟩
    case post =>
      intro v γ' hpost
      simp only [DecoderGetBits.spec, calleeEntry_def, updLocal_glob] at hpost
      obtain ⟨hv, hγ'⟩ := hpost
      have hio := getBits_io (decOf γ hsd) 1
      rcases hp : getBits (decOf γ hsd) 1 with ⟨bits, d1⟩
      rw [hp] at hv hγ' hio
      simp only at hv hγ' hio
      have hl1 : d1.input.length = 32 ∧ d1.window.length = 256 := by
        rw [hio.1, hio.2]; exact ⟨(decOf_lengths blk).1, (decOf_lengths blk).2.1⟩
      have h0 := blk.2.1
      have hfit : hsd.toNat + 296 ≤ (memory γ).length := by
        have := blk.2.2.2; rw [decSize] at this; simpa using this
      wp_if h1
      · refine WpD.retv rfl ?_
        wp_eval at h1 ⊢
        simp only [stTagBit, hp, ← hv, h1, NO_BITS]
        exact ⟨rfl, hγ'⟩
      · wp_if h2
        · refine WpD.retv rfl ?_
          wp_eval at h1 h2 ⊢
          simp only [stTagBit, hp, ← hv, NO_BITS]
          rw [if_neg (by omega), if_pos (by omega)]
          exact ⟨rfl, hγ'⟩
        · wp_steps
          refine store_seq_g (i := hsd + 3) (v := 0) rfl rfl (by omega)
            (by lenb dec_len hγ' blk hl1)
            (dec_st (d' := { d1 with outputIndex := 0 }) hγ' blk hl1 3 (by omega) rfl (dec_set_3 _ _)) ?_
          refine WpD.retv rfl ?_
          wp_eval at h1 h2 ⊢
          simp only [stTagBit, hp, ← hv, NO_BITS]
          rw [if_neg (by omega), if_neg (by omega)]
          exact ⟨rfl, rfl⟩
  · exact hpre.elim

end HS

theorem heatshrink_decoder_st_tag_bit_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.DecoderStTagBit.contract Heatshrink.Specs.library.table "decoder_st_tag_bit" :=
  HS.decoderStTagBit_wp
