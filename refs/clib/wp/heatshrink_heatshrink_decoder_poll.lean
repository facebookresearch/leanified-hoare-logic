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

theorem writeBlock_writeBlock {contents first second : List Int} {base : Int}
    (sameLength : first.length = second.length)
    (fits : base.toNat + first.length ≤ contents.length) :
    writeBlock (writeBlock contents base first) base second = writeBlock contents base second := by
  have prefixLength : (contents.take base.toNat).length = base.toNat := by
    rw [List.length_take]; omega
  have keepsPrefix : (writeBlock contents base first).take base.toNat = contents.take base.toNat := by
    unfold writeBlock
    rw [List.append_assoc, List.take_left' prefixLength]
  have keepsSuffix : (writeBlock contents base first).drop (base.toNat + second.length)
      = contents.drop (base.toNat + second.length) := by
    unfold writeBlock
    rw [List.drop_left' (by rw [List.length_append, prefixLength, sameLength]), sameLength]
  show (writeBlock contents base first).take base.toNat ++ second
      ++ (writeBlock contents base first).drop (base.toNat + second.length) = _
  rw [keepsPrefix, keepsSuffix]
  rfl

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

theorem region_writeBlock_self {state : Globals} {base : Int} {cells : List Int}
    (fits : base.toNat + cells.length ≤ (memory state).length) :
    region (withMemory state (writeBlock (memory state) base cells)) base cells.length = cells := by
  have prefixLength : ((memory state).take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  rw [region, memory_withMemory, writeBlock, List.append_assoc, List.drop_left' prefixLength,
    Int.toNat_natCast, List.take_left' rfl]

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

theorem decOf_putDec {state : Globals} {hsd : Int} {d : Dec}
    (block : DecoderBlock state hsd) (input : d.input.length = 32)
    (window : d.window.length = 256) :
    decOf (putDec state hsd d) hsd = d := by
  obtain ⟨_, base, -, fits⟩ := block
  have length : d.cells.length = 296 := by simp [Dec.cells, input, window]
  rw [decSize] at fits
  have read : region (putDec state hsd d) hsd Decoder.size = d.cells := by
    have := region_writeBlock_self (state := state) (base := hsd) (cells := d.cells)
      (by rw [length]; omega)
    rw [length] at this
    rw [decSize]; exact this
  rw [decOf, read]
  obtain ⟨_, _, _, _, _, _, _, _, input', window'⟩ := d
  simp only at input window
  simp [Dec.ofCells, Dec.cells, input, window, List.take_of_length_le]

theorem putDecMem_decOf {state : Globals} {hsd : Int} (block : DecoderBlock state hsd) :
    putDecMem (memory state) hsd (decOf state hsd) = memory state := by
  have cells_eq := (decOf_lengths block).2.2
  unfold putDecMem
  rw [cells_eq]
  exact writeBlock_region_self block.2

theorem putDec_decOf {state : Globals} {hsd : Int} (block : DecoderBlock state hsd) :
    putDec state hsd (decOf state hsd) = state := by
  unfold putDec; rw [putDecMem_decOf block, withMemory_self]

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

/-- A length bound through the glob of a state built by updates. -/
macro "lenb " h:term : tactic =>
  `(tactic| first
    | omega
    | (rw [$h:term]; omega)
    | (simp only [LHL.WP.updLocal_glob]; rw [$h:term]; omega)
    | (simp only [LHL.WP.updLocal_glob, LHL.WP.calleeEntry_def]; rw [$h:term]; omega)
    | (simp only [LHL.WP.updLocal_glob, LHL.WP.calleeEntry_def] at *; rw [$h:term]; omega))

theorem emitBytes_append (c : List Int) (buf os : Int) (l1 l2 : List Int) :
    emitBytes c buf os (l1 ++ l2) = emitBytes (emitBytes c buf os l1) buf os l2 := by
  induction l1 generalizing c with
  | nil => rfl
  | cons v rest ih => exact ih _

theorem emitBytes_length (c : List Int) (buf os : Int) (l : List Int) :
    (emitBytes c buf os l).length = c.length := by
  induction l generalizing c with
  | nil => rfl
  | cons v rest ih => rw [emitBytes, ih]; simp [emitByte]

/-- One `emitByte`: the counter advances, the byte lands at the old counter. -/
theorem emitByte_effect {contents : List Int} {buf outputSize value : Int}
    (counterInside : 0 ≤ outputSize ∧ outputSize.toNat < contents.length)
    (countRange : 0 ≤ contents.getD outputSize.toNat 0 ∧
      contents.getD outputSize.toNat 0 + 1 < 18446744073709551616)
    (byteInside : 0 ≤ buf + contents.getD outputSize.toNat 0 ∧
      (buf + contents.getD outputSize.toNat 0).toNat < contents.length)
    (apart : (buf + contents.getD outputSize.toNat 0).toNat ≠ outputSize.toNat) :
    let after := emitByte contents buf outputSize value
    let start := (buf + contents.getD outputSize.toNat 0).toNat
    after.length = contents.length ∧
      after.getD outputSize.toNat 0 = contents.getD outputSize.toNat 0 + 1 ∧
      after.getD start 0 = BV.norm 8 value ∧
      ∀ address : Nat, address ≠ outputSize.toNat → address ≠ start →
        after.getD address 0 = contents.getD address 0 := by
  intro after start
  have counted : BV.binaryTotal 64 .add (contents.getD outputSize.toNat 0) 1 =
      contents.getD outputSize.toNat 0 + 1 := add64_one countRange.1 countRange.2
  simp only [after, start, emitByte, counted]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne apart,
      List.getElem?_set_self counterInside.2]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using byteInside.2)]
    rfl
  · intro address notCounter notStart
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm notStart),
      List.getElem?_set_ne (Ne.symm notCounter), ← List.getD_eq_getElem?_getD]

theorem emitBytes_effect {contents bytes : List Int} {buf outputSize : Int}
    (counterInside : 0 ≤ outputSize ∧ outputSize.toNat < contents.length)
    (countRange : 0 ≤ contents.getD outputSize.toNat 0 ∧
      contents.getD outputSize.toNat 0 + bytes.length < 18446744073709551616)
    (bytesInside : 0 ≤ buf + contents.getD outputSize.toNat 0 ∧
      (buf + contents.getD outputSize.toNat 0).toNat + bytes.length ≤ contents.length)
    (counterNotBytes : Disjoint outputSize 1 (buf + contents.getD outputSize.toNat 0) bytes.length) :
    let after := emitBytes contents buf outputSize bytes
    let start := (buf + contents.getD outputSize.toNat 0).toNat
    after.length = contents.length ∧
      after.getD outputSize.toNat 0 = contents.getD outputSize.toNat 0 + bytes.length ∧
      (after.drop start).take bytes.length = bytes.map (BV.norm 8) ∧
      ∀ address : Nat, address ≠ outputSize.toNat →
        (address < start ∨ start + bytes.length ≤ address) →
        after.getD address 0 = contents.getD address 0 := by
  induction bytes generalizing contents with
  | nil =>
      intro after start
      refine ⟨rfl, by simp [after, emitBytes], by simp, fun _ _ _ => rfl⟩
  | cons value rest ih =>
      intro after start
      unfold Disjoint at counterNotBytes
      simp only [List.length_cons] at countRange bytesInside counterNotBytes ⊢
      push_cast at countRange counterNotBytes ⊢
      have apart : (buf + contents.getD outputSize.toNat 0).toNat ≠ outputSize.toNat := by
        omega
      obtain ⟨length₁, counter₁, byte₁, frame₁⟩ :=
        emitByte_effect (value := value) counterInside (by omega) (by omega) apart
      obtain ⟨length₂, counter₂, block₂, frame₂⟩ :=
        @ih (emitByte contents buf outputSize value) (by omega) (by rw [counter₁]; omega)
          (by rw [counter₁]; omega) (by unfold Disjoint; rw [counter₁]; omega)
      have next : (buf + (emitByte contents buf outputSize value).getD outputSize.toNat 0).toNat =
          start + 1 := by
        rw [counter₁]; simp only [start]; omega
      rw [next] at block₂ frame₂
      have atStart : after.getD start 0 = BV.norm 8 value := by
        rw [← byte₁]
        exact frame₂ start (by simp only [start]; omega) (Or.inl (by omega))
      have startInside : start < after.length := by
        simp only [after, emitBytes]; rw [length₂, length₁]; simp only [start]; omega
      refine ⟨by simp only [after, emitBytes]; rw [length₂, length₁], ?_, ?_, ?_⟩
      · simp only [after, emitBytes]; rw [counter₂, counter₁]; omega
      · rw [List.drop_eq_getElem_cons startInside, List.take_succ_cons, List.map_cons]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem startInside] at atStart
        simp only [Option.getD_some] at atStart
        rw [atStart]
        exact congrArg _ block₂
      · intro address notCounter outside
        have notStart : address ≠ start := by omega
        rw [← frame₁ address notCounter notStart]
        exact frame₂ address notCounter (by omega)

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

/-- Name the current state. -/
theorem at_state {F : ProcTable} {Γ : Contracts} {c : Cmd} {Q : Exit → Prop} {σ : State}
    (h : ∀ σ', σ' = σ → WpD F Γ c Q σ') : WpD F Γ c Q σ := h σ rfl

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

theorem dec_set_5 (d : Dec) (v : Int) : { d with state := v }.cells = d.cells.set 5 v := by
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

end HS
namespace HS
open LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

theorem bvx_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_add]

theorem bvx_sub (w : Nat) (a b : Int) : BV.binaryTotal w .sub a b = (a - b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_sub]

theorem bvx_ult (w : Nat) (a b : Int) :
    BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) := by
  simp only [BV.relation, Lib.bvCmp_ult]

theorem bvx_val_range {w : Nat} (x : BitVec w) : 0 ≤ LHL.BV.val x ∧ LHL.BV.val x < 2 ^ w := by
  have bound := x.isLt
  refine ⟨Int.natCast_nonneg _, ?_⟩
  change ((x.toNat : Nat) : Int) < 2 ^ w
  exact_mod_cast bound

theorem bvx_norm_range (w : Nat) (v : Int) : 0 ≤ BV.norm w v ∧ BV.norm w v < 2 ^ w :=
  bvx_val_range _

theorem bvx_apply_range {w : Nat} {op : BvBinOp} {a b v : Int}
    (h : BvBinOp.apply w op a b = .ok v) : 0 ≤ v ∧ v < 2 ^ w := by
  cases op <;> simp only [BvBinOp.apply, Except.ok.injEq] at h <;> (try split at h) <;>
    first | (subst h; exact bvx_val_range _) | (simp at h; done) |
      (simp only [Except.ok.injEq] at h; subst h; exact bvx_val_range _)

theorem bvx_range (w : Nat) (op : BvBinOp) (a b : Int) :
    0 ≤ BV.binaryTotal w op a b ∧ BV.binaryTotal w op a b < 2 ^ w := by
  have positive : (0 : Int) < 2 ^ w := by exact_mod_cast Nat.two_pow_pos w
  unfold BV.binaryTotal
  rcases h : BvBinOp.apply w op a b with k | v
  · exact ⟨Int.le_refl 0, positive⟩
  · exact bvx_apply_range h

section DecFactsSection
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs.DecoderModel

theorem norm_range_DecStepWf (width : Nat) (value : Int) :
    0 ≤ BV.norm width value ∧ BV.norm width value < 2 ^ width := by
  exact bvx_norm_range width value

theorem binaryTotal_range_DecStepWf (width : Nat) (op : BvBinOp) (left right : Int) :
    0 ≤ BV.binaryTotal width op left right ∧ BV.binaryTotal width op left right < 2 ^ width := by
  exact bvx_range width op left right

/-- A 64-bit subtraction that does not wrap. -/
theorem sub64_eq_DecStepWf {left right : Int} (rightRange : 0 ≤ right ∧ right ≤ left)
    (leftFits : FitsSize left) :
    BV.binaryTotal 64 .sub left right = left - right := by
  obtain ⟨leftLow, leftHigh⟩ := leftFits
  simp only [bvx_sub, Int.reducePow]; omega

/-- A 16-bit increment that does not wrap. -/
theorem add16_one_DecStepWf {value : Int} (nonnegative : 0 ≤ value) (below : value + 1 < 65536) :
    BV.binaryTotal 16 .add value 1 = value + 1 := by
  simp only [bvx_add, Int.reducePow]; omega

theorem ult64_iff_DecStepWf {left right : Int} (leftRange : 0 ≤ left ∧ left < 18446744073709551616)
    (rightRange : 0 ≤ right ∧ right < 18446744073709551616) :
    BV.relation 64 .ult left right = true ↔ left < right := by
  simp only [bvx_ult, Int.reducePow, decide_eq_true_eq]; omega

/-- Shifting a single bit right leaves a single bit or nothing. -/
theorem decBitIndex_lshr_DecStepWf {bitIndex : Int} (single : DecBitIndex bitIndex) :
    DecBitIndex (BV.binaryTotal 8 .lshr bitIndex 1) := by
  rcases single with zero | ⟨shift, below, rfl⟩
  · subst zero
    exact Or.inl (by decide)
  · match shift, below with
    | 0, _ => exact Or.inl (by decide)
    | 1, _ => exact Or.inr ⟨0, by decide, by decide⟩
    | 2, _ => exact Or.inr ⟨1, by decide, by decide⟩
    | 3, _ => exact Or.inr ⟨2, by decide, by decide⟩
    | 4, _ => exact Or.inr ⟨3, by decide, by decide⟩
    | 5, _ => exact Or.inr ⟨4, by decide, by decide⟩
    | 6, _ => exact Or.inr ⟨5, by decide, by decide⟩
    | 7, _ => exact Or.inr ⟨6, by decide, by decide⟩
    | _ + 8, below => exact absurd below (by omega)

theorem byteString_set_DecStepWf {values : List Int} (bytes : ByteString values) (index : Nat)
    (value : Int) (byte : 0 ≤ value ∧ value < 256) : ByteString (values.set index value) := by
  intro element member
  rcases List.mem_or_eq_of_mem_set member with old | new
  · exact bytes element old
  · exact new ▸ byte

/-- `DecWf` without its condition on `state`, which a pass overwrites. -/
def WfCore_DecStepWf (d : Dec) : Prop :=
  d.input.length = 32 ∧ d.window.length = 256 ∧
    ByteString d.input ∧ ByteString d.window ∧
    0 ≤ d.inputSize ∧ d.inputSize ≤ 32 ∧
    (d.inputSize = 0 → d.inputIndex = 0) ∧
    (d.inputSize ≠ 0 → 0 ≤ d.inputIndex ∧ d.inputIndex < d.inputSize) ∧
    0 ≤ d.currentByte ∧ d.currentByte < 256 ∧ DecBitIndex d.bitIndex ∧
    0 ≤ d.headIndex ∧ d.headIndex < 65536 ∧
    0 ≤ d.outputIndex ∧ d.outputIndex < 65536 ∧
    0 ≤ d.outputCount ∧ d.outputCount < 65536

theorem WfCore_DecStepWf.outputIndexRange {d : Dec} (wf : WfCore_DecStepWf d) :
    0 ≤ d.outputIndex ∧ d.outputIndex < 65536 :=
  ⟨wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem WfCore_DecStepWf.outputCountRange {d : Dec} (wf : WfCore_DecStepWf d) :
    0 ≤ d.outputCount ∧ d.outputCount < 65536 :=
  ⟨wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

def Reached_DecStepWf (state : Int) : Prop :=
  state = Decoder.TAG_BIT ∨ state = Decoder.YIELD_LITERAL ∨
    state = Decoder.BACKREF_INDEX_LSB ∨ state = Decoder.BACKREF_COUNT_LSB ∨
    state = Decoder.YIELD_BACKREF

theorem decWf_iff_DecStepWf (d : Dec) : DecWf d ↔ WfCore_DecStepWf d ∧ Reached_DecStepWf d.state := by
  simp only [DecWf, WfCore_DecStepWf, Reached_DecStepWf, and_assoc]

theorem loadByte_wf_DecStepWf {d : Dec} (wf : WfCore_DecStepWf d) (nonempty : d.inputSize ≠ 0) :
    WfCore_DecStepWf (loadByte d) := by
  obtain ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh, _, indexRange,
    _, _, _, headRange⟩ := wf
  obtain ⟨indexLow, indexHigh⟩ := indexRange nonempty
  have incremented : BV.binaryTotal 16 .add d.inputIndex 1 = d.inputIndex + 1 :=
    add16_one_DecStepWf indexLow (by omega)
  have byte := norm_range_DecStepWf 8 (d.input.getD d.inputIndex.toNat 0)
  have single : DecBitIndex 128 := Or.inr ⟨7, by decide, by decide⟩
  unfold loadByte
  simp only [incremented]
  split
  · refine ⟨inputLength, windowLength, inputBytes, windowBytes, ?_⟩
    simp only
    exact ⟨by decide, by decide, fun _ => trivial, fun absurd => (absurd rfl).elim, byte.1,
      byte.2, single, headRange⟩
  · refine ⟨inputLength, windowLength, inputBytes, windowBytes, ?_⟩
    simp only
    exact ⟨sizeLow, sizeHigh, fun empty => absurd empty nonempty,
      fun _ => ⟨by omega, by omega⟩, byte.1, by simpa using byte.2, single, headRange⟩

theorem getBitsLoop_wf_DecStepWf :
    ∀ (count : Nat) (acc : Int) (d : Dec), WfCore_DecStepWf d → WfCore_DecStepWf (getBitsLoop count acc d).2
  | 0, _, _, wf => wf
  | count + 1, acc, d, wf => by
      unfold getBitsLoop
      split
      · exact wf
      · rename_i available
        apply getBitsLoop_wf_DecStepWf
        have loaded : WfCore_DecStepWf (if d.bitIndex = 0 then loadByte d else d) := by
          split
          · exact loadByte_wf_DecStepWf wf (fun empty => available ⟨by assumption, empty⟩)
          · exact wf
        obtain ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh,
          emptyIndex, indexRange, byteLow, byteHigh, single, rest⟩ := loaded
        exact ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh,
          emptyIndex, indexRange, byteLow, byteHigh, decBitIndex_lshr_DecStepWf single, rest⟩

theorem getBits_wf_DecStepWf {d : Dec} (wf : WfCore_DecStepWf d) (count : Int) :
    WfCore_DecStepWf (getBits d count).2 := by
  unfold getBits
  split
  · exact wf
  · split
    · exact wf
    · exact getBitsLoop_wf_DecStepWf _ _ _ wf

theorem norm8_reached_DecStepWf {state : Int} (reached : Reached_DecStepWf state) :
    BV.norm 8 state = state := by
  rcases reached with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Fields reset to 16-bit values keep the decoder well formed. -/
theorem wfCore_counters_DecStepWf {d : Dec} (wf : WfCore_DecStepWf d) (outputIndex outputCount : Int)
    (indexRange : 0 ≤ outputIndex ∧ outputIndex < 65536)
    (countRange : 0 ≤ outputCount ∧ outputCount < 65536) :
    WfCore_DecStepWf { d with outputIndex := outputIndex, outputCount := outputCount } := by
  obtain ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh, emptyIndex,
    indexInside, byteLow, byteHigh, single, headLow, headHigh, _⟩ := wf
  exact ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh, emptyIndex,
    indexInside, byteLow, byteHigh, single, headLow, headHigh, indexRange.1, indexRange.2,
    countRange.1, countRange.2⟩

/-- One byte written into the window at the head, the head advanced. -/
theorem wfCore_push_DecStepWf {d : Dec} (wf : WfCore_DecStepWf d) (slot : Nat) (byte : Int)
    (byteRange : 0 ≤ byte ∧ byte < 256) (head : Int) (headRange : 0 ≤ head ∧ head < 65536) :
    WfCore_DecStepWf { d with window := d.window.set slot byte, headIndex := head } := by
  obtain ⟨inputLength, windowLength, inputBytes, windowBytes, sizeLow, sizeHigh, emptyIndex,
    indexInside, byteLow, byteHigh, single, _, _, rest⟩ := wf
  exact ⟨inputLength, by simpa using windowLength, inputBytes,
    byteString_set_DecStepWf windowBytes slot byte byteRange, sizeLow, sizeHigh, emptyIndex,
    indexInside, byteLow, byteHigh, single, headRange.1, headRange.2, rest⟩

theorem stTagBit_wf_DecStepWf {d : Dec} (wf : WfCore_DecStepWf d) :
    WfCore_DecStepWf (stTagBit d).2 ∧ Reached_DecStepWf (stTagBit d).1 := by
  have got := getBits_wf_DecStepWf wf 1
  unfold stTagBit
  generalize getBits d 1 = result at got
  obtain ⟨bits, d'⟩ := result
  dsimp only
  split
  · exact ⟨got, Or.inl rfl⟩
  · split
    · exact ⟨got, Or.inr (Or.inl rfl)⟩
    · exact ⟨wfCore_counters_DecStepWf got 0 d'.outputCount (by decide) got.outputCountRange,
         Or.inr (Or.inr (Or.inl rfl))⟩

theorem stBackrefIndexLsb_wf_DecStepWf {d : Dec} (wf : WfCore_DecStepWf d) :
    WfCore_DecStepWf (stBackrefIndexLsb d).2 ∧ Reached_DecStepWf (stBackrefIndexLsb d).1 := by
  have got := getBits_wf_DecStepWf wf 8
  unfold stBackrefIndexLsb
  generalize getBits d 8 = result at got
  obtain ⟨bits, d'⟩ := result
  dsimp only
  split
  · exact ⟨got, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨wfCore_counters_DecStepWf got _ 0 (binaryTotal_range_DecStepWf 16 _ _ _) (by decide),
      Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

theorem stBackrefCountLsb_wf_DecStepWf {d : Dec} (wf : WfCore_DecStepWf d) :
    WfCore_DecStepWf (stBackrefCountLsb d).2 ∧ Reached_DecStepWf (stBackrefCountLsb d).1 := by
  have got := getBits_wf_DecStepWf wf 4
  unfold stBackrefCountLsb
  generalize getBits d 4 = result at got
  obtain ⟨bits, d'⟩ := result
  dsimp only
  split
  · exact ⟨got, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact ⟨wfCore_counters_DecStepWf got d'.outputIndex _ got.outputIndexRange (binaryTotal_range_DecStepWf 16 _ _ _),
      Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem stYieldLiteral_wf_DecStepWf {d : Dec} {count bufSize : Int} (wf : WfCore_DecStepWf d)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) (bufFits : FitsSize bufSize) :
    let result := stYieldLiteral d count bufSize
    WfCore_DecStepWf result.2.1 ∧ Reached_DecStepWf result.1 ∧ count + result.2.2.length ≤ bufSize ∧
      ByteString result.2.2 := by
  have got := getBits_wf_DecStepWf wf 8
  unfold stYieldLiteral
  split
  · rename_i room
    have below : count < bufSize :=
      (ult64_iff_DecStepWf ⟨countRange.1, by have := bufFits.2; omega⟩ bufFits).1 room
    generalize getBits d 8 = result at got
    obtain ⟨byte, d'⟩ := result
    dsimp only
    split
    · exact ⟨got, Or.inr (Or.inl rfl), by simp; omega, fun _ absurd => by simp at absurd⟩
    · have literal := norm_range_DecStepWf 8 (BV.binaryTotal 16 .and byte 0xFF)
      refine ⟨wfCore_push_DecStepWf got _ _ literal _ (binaryTotal_range_DecStepWf 16 _ _ _), Or.inl rfl,
        by simp; omega, ?_⟩
      intro value member
      simp only [List.mem_singleton] at member
      exact member ▸ literal
  · exact ⟨wf, Or.inr (Or.inl rfl), by simp; omega, fun _ absurd => by simp at absurd⟩

theorem backrefLoop_wf_DecStepWf :
    ∀ (count : Nat) (d : Dec) (pushed : List Int), WfCore_DecStepWf d → ByteString pushed →
      let result := backrefLoop count d pushed
      WfCore_DecStepWf result.1 ∧ result.2.length = pushed.length + count ∧ ByteString result.2
  | 0, _, _, wf, bytes => ⟨wf, rfl, bytes⟩
  | count + 1, d, pushed, wf, bytes => by
      unfold backrefLoop
      have byte := norm_range_DecStepWf 8
        (d.window.getD (BV.binaryTotal 32 .and
          (BV.binaryTotal 32 .sub d.headIndex d.outputIndex) 255).toNat 0)
      have next := backrefLoop_wf_DecStepWf count _ (pushed ++ [BV.norm 8 _])
        (wfCore_push_DecStepWf wf (BV.binaryTotal 32 .and d.headIndex 255).toNat _ byte
          (BV.binaryTotal 16 .add d.headIndex 1) (binaryTotal_range_DecStepWf 16 _ _ _)) (by
          intro value member
          rcases List.mem_append.1 member with old | new
          · exact bytes value old
          · simp only [List.mem_singleton] at new
            exact new ▸ byte)
      refine ⟨next.1, ?_, next.2.2⟩
      rw [next.2.1]
      simp
      omega

theorem stYieldBackref_wf_DecStepWf {d : Dec} {count bufSize : Int} (wf : WfCore_DecStepWf d)
    (countRange : 0 ≤ count ∧ count ≤ bufSize) (bufFits : FitsSize bufSize) :
    let result := stYieldBackref d count bufSize
    WfCore_DecStepWf result.2.1 ∧ Reached_DecStepWf result.1 ∧ count + result.2.2.length ≤ bufSize ∧
      ByteString result.2.2 := by
  have roomEq : BV.binaryTotal 64 .sub bufSize count = bufSize - count := sub64_eq_DecStepWf countRange bufFits
  have outputRange : 0 ≤ d.outputCount ∧ d.outputCount < 65536 :=
    wf.outputCountRange
  have roomFits : 0 ≤ bufSize - count ∧ bufSize - count < 18446744073709551616 := by
    have := bufFits.2
    omega
  unfold stYieldBackref
  simp only [roomEq]
  split
  · rename_i positive
    have positive : 0 < bufSize - count := (ult64_iff_DecStepWf (by decide) roomFits).1 positive
    have chosen : 0 ≤ (if BV.relation 64 .ult d.outputCount (bufSize - count) = true then
        d.outputCount else bufSize - count) ∧
        (if BV.relation 64 .ult d.outputCount (bufSize - count) = true then
          d.outputCount else bufSize - count) ≤ bufSize - count := by
      split
      · rename_i fewer
        have := (ult64_iff_DecStepWf ⟨outputRange.1, by omega⟩ roomFits).1 fewer
        omega
      · omega
    generalize (if BV.relation 64 .ult d.outputCount (bufSize - count) = true then
        d.outputCount else bufSize - count) = n at chosen ⊢
    have looped := backrefLoop_wf_DecStepWf n.toNat d [] wf (fun _ absurd => by simp at absurd)
    generalize backrefLoop n.toNat d [] = result at looped
    obtain ⟨d', pushed⟩ := result
    obtain ⟨core, length, bytes⟩ := looped
    simp only [List.length_nil, Nat.zero_add] at length
    have fits : count + (pushed.length : Int) ≤ bufSize := by
      rw [length]
      omega
    have core' := wfCore_counters_DecStepWf core d'.outputIndex
      (BV.binaryTotal 16 .sub d'.outputCount n)
      core.outputIndexRange
      (binaryTotal_range_DecStepWf 16 _ _ _)
    dsimp only
    split
    · exact ⟨core', Or.inl rfl, fits, bytes⟩
    · exact ⟨core', Or.inr (Or.inr (Or.inr (Or.inr rfl))), fits, bytes⟩
  · exact ⟨wf, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp; omega,
      fun _ absurd => by simp at absurd⟩

theorem decStep_wf {d d1 : Dec} {count bufSize next : Int} {bytes : List Int}
    (wf : DecWf d) (countRange : 0 ≤ count ∧ count ≤ bufSize) (bufFits : FitsSize bufSize)
    (step : decStep d count bufSize = some (next, d1, bytes)) :
    DecWf { d1 with state := BV.norm 8 next } ∧ count + bytes.length ≤ bufSize ∧
      ByteString bytes := by
  obtain ⟨core, _⟩ := (decWf_iff_DecStepWf d).1 wf
  have stored : ∀ {next : Int} {d1 : Dec}, WfCore_DecStepWf d1 → Reached_DecStepWf next →
      DecWf { d1 with state := BV.norm 8 next } := fun stepped reached => by
    rw [decWf_iff_DecStepWf, norm8_reached_DecStepWf reached]
    exact ⟨stepped, reached⟩
  have noBytes : ByteString [] := fun _ absurd => by simp at absurd
  unfold decStep at step
  split at step
  · cases step
    obtain ⟨stepped, reached⟩ := stTagBit_wf_DecStepWf core
    exact ⟨stored stepped reached, by simpa using countRange.2, noBytes⟩
  split at step
  · have facts := stYieldLiteral_wf_DecStepWf core countRange bufFits
    generalize stYieldLiteral d count bufSize = result at facts step
    cases step
    obtain ⟨stepped, reached, fits, bytes⟩ := facts
    exact ⟨stored stepped reached, fits, bytes⟩
  split at step
  · cases step
    obtain ⟨stepped, reached⟩ := stBackrefIndexLsb_wf_DecStepWf core
    exact ⟨stored stepped reached, by simpa using countRange.2, noBytes⟩
  split at step
  · cases step
    obtain ⟨stepped, reached⟩ := stBackrefCountLsb_wf_DecStepWf core
    exact ⟨stored stepped reached, by simpa using countRange.2, noBytes⟩
  split at step
  · have facts := stYieldBackref_wf_DecStepWf core countRange bufFits
    generalize stYieldBackref d count bufSize = result at facts step
    cases step
    obtain ⟨stepped, reached, fits, bytes⟩ := facts
    exact ⟨stored stepped reached, fits, bytes⟩
  · cases step

end DecFactsSection
end HS
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

theorem cell_putDec_out {γ : GlobalState} {hsd : Int} {d : Dec} (blk : DecoderBlock γ hsd)
    (hl : d.input.length = 32 ∧ d.window.length = 256) {a : Int} (ha0 : 0 ≤ a)
    (ha : a + 1 ≤ hsd ∨ hsd + 296 ≤ a) : cell (putDec γ hsd d) a = cell γ a := by
  simp only [cell, List.getD_eq_getElem?_getD]
  have := blk.2.1
  have := dec_rd_out (g := putDec γ hsd d) rfl blk hl a.toNat (by omega)
  simpa [memory] using this

theorem putDec_length {γ : GlobalState} {hsd : Int} {d : Dec} (blk : DecoderBlock γ hsd)
    (hl : d.input.length = 32 ∧ d.window.length = 256) :
    (memory (putDec γ hsd d)).length = (memory γ).length := by
  exact dec_len (g := putDec γ hsd d) rfl blk hl

/-- The hypotheses on an output area apart from the decoder block. -/
structure OutOK (γ : GlobalState) (hsd buf bufSize os : Int) : Prop where
  blk : DecoderBlock γ hsd
  ho0 : 0 ≤ os
  hofit : os.toNat + 1 ≤ (memory γ).length
  hb0 : 0 ≤ buf
  hbfit : buf.toNat + bufSize.toNat ≤ (memory γ).length
  hbs0 : 0 ≤ bufSize
  hbs : bufSize < 18446744073709551616
  hc0 : 0 ≤ cell γ os
  hcb : cell γ os ≤ bufSize
  hd1 : hsd + 296 ≤ buf ∨ buf + bufSize ≤ hsd
  hd2 : hsd + 296 ≤ os ∨ os + 1 ≤ hsd
  hd3 : buf + bufSize ≤ os ∨ os + 1 ≤ buf

theorem out_emit {γ : GlobalState} {hsd buf bufSize os : Int} (h : OutOK γ hsd buf bufSize os)
    {p : List Int} (hp : cell γ os + p.length ≤ bufSize) :
    (emitBytes (memory γ) buf os p).length = (memory γ).length ∧
      (emitBytes (memory γ) buf os p).getD os.toNat 0 = cell γ os + p.length ∧
      ∀ a : Nat, (a < hsd.toNat ∨ hsd.toNat + 296 ≤ a) → a ≠ os.toNat →
        (a < (buf + cell γ os).toNat ∨ (buf + cell γ os).toNat + p.length ≤ a) →
          (emitBytes (memory γ) buf os p).getD a 0 = (memory γ).getD a 0 := by
  have hc : (memory γ).getD os.toNat 0 = cell γ os := rfl
  obtain ⟨hlen, hcnt, -, hfr⟩ := emitBytes_effect (contents := memory γ) (bytes := p) (buf := buf)
    (outputSize := os) ⟨h.ho0, by have := h.hofit; omega⟩ (by rw [hc]; have := h.hc0; have := h.hbs; omega)
    (by rw [hc]; have := h.hc0; have := h.hb0; have := h.hbfit; omega)
    (by rw [hc]; unfold Disjoint; have := h.hd3; have := h.hc0; omega)
  rw [hc] at hcnt hfr
  exact ⟨hlen, hcnt, fun a _ ha hb => hfr a ha hb⟩

theorem out_block {γ : GlobalState} {hsd buf bufSize os : Int} (h : OutOK γ hsd buf bufSize os)
    {p : List Int} : DecoderBlock (withMemory γ (emitBytes (memory γ) buf os p)) hsd := by
  have blk := h.blk
  refine ⟨blk.1, blk.2.1, blk.2.2.1, ?_⟩
  rw [memory_withMemory, emitBytes_length]; exact blk.2.2.2

theorem out_cell {γ : GlobalState} {hsd buf bufSize os : Int} (h : OutOK γ hsd buf bufSize os)
    {p : List Int} (hp : cell γ os + p.length ≤ bufSize) {d : Dec}
    (hl : d.input.length = 32 ∧ d.window.length = 256) :
    cell (putDec (withMemory γ (emitBytes (memory γ) buf os p)) hsd d) os = cell γ os + p.length := by
  rw [cell_putDec_out (out_block h) hl h.ho0 (by have := h.hd2; omega)]
  simp only [cell, memory_withMemory]
  exact (out_emit h hp).2.1

theorem out_final {γ : GlobalState} {hsd buf bufSize os : Int} (h : OutOK γ hsd buf bufSize os)
    {p : List Int} (hp : cell γ os + p.length ≤ bufSize) {d : Dec}
    (hl : d.input.length = 32 ∧ d.window.length = 256) :
    putDec (withMemory γ (emitBytes (memory γ) buf os p)) hsd d =
      withMemory γ (emitBytes (putDecMem (memory γ) hsd d) buf os p) := by
  have blk := h.blk
  have fit := blk.2.2.2; rw [decSize] at fit
  have h0 := blk.2.1
  have hc0 := h.hc0
  have hbfit := h.hbfit
  have hd1 := h.hd1; have hd2 := h.hd2; have hd3 := h.hd3
  have hofit := h.hofit; have ho0 := h.ho0; have hb0 := h.hb0; have hbs := h.hbs
  have hc : (memory γ).getD os.toNat 0 = cell γ os := rfl
  simp only [putDec, withMemory_withMemory, memory_withMemory, putDecMem]
  congr 1
  rw [emitBytes_writeBlock] <;> (try simp only [Disjoint, dec_cells_length, hl.1, hl.2, hc]) <;> omega

theorem putDec_putDec {γ : GlobalState} {hsd : Int} {d d1 : Dec} (blk : DecoderBlock γ hsd)
    (hl : d.input.length = 32 ∧ d.window.length = 256)
    (hl1 : d1.input.length = 32 ∧ d1.window.length = 256) :
    putDec (putDec γ hsd d) hsd d1 = putDec γ hsd d1 := by
  have fit := blk.2.2.2; rw [decSize] at fit
  simp only [putDec, withMemory_withMemory, memory_withMemory, putDecMem]
  rw [writeBlock_writeBlock (by rw [dec_cells_length, dec_cells_length, hl.1, hl.2, hl1.1, hl1.2])
    (by rw [dec_cells_length, hl.1, hl.2]; simpa using fit)]

theorem out_step {γ : GlobalState} {hsd buf bufSize os : Int} (h : OutOK γ hsd buf bufSize os)
    {p bytes : List Int} (hp : cell γ os + p.length + bytes.length ≤ bufSize) {d d1 : Dec}
    (hl : d.input.length = 32 ∧ d.window.length = 256)
    (hl1 : d1.input.length = 32 ∧ d1.window.length = 256) :
    withMemory (putDec (withMemory γ (emitBytes (memory γ) buf os p)) hsd d)
      (decoderOutputMemory (putDec (withMemory γ (emitBytes (memory γ) buf os p)) hsd d) hsd d1 buf os bytes) =
    putDec (withMemory γ (emitBytes (memory γ) buf os (p ++ bytes))) hsd d1 := by
  obtain ⟨hlen, hcnt, -⟩ := out_emit h (p := p) (by omega)
  have blk := h.blk
  have fit := blk.2.2.2; rw [decSize] at fit
  have h0 := blk.2.1
  have hc0 := h.hc0
  have hbfit := h.hbfit
  have hd1 := h.hd1; have hd2 := h.hd2; have hd3 := h.hd3
  have hofit := h.hofit; have ho0 := h.ho0; have hb0 := h.hb0; have hbs := h.hbs
  have hcl : d1.cells.length = 296 := by rw [dec_cells_length, hl1.1, hl1.2]
  have hcl0 : d.cells.length = 296 := by rw [dec_cells_length, hl.1, hl.2]
  have hcnt' : List.getD (emitBytes (memory γ) buf os p) os.toNat 0 = cell γ os + p.length := hcnt
  simp only [decoderOutputMemory, putDec, withMemory_withMemory, memory_withMemory, putDecMem,
    emitBytes_append]
  rw [writeBlock_writeBlock (by rw [hcl0, hcl]) (by rw [hcl0, hlen]; omega)]
  congr 1
  rw [emitBytes_writeBlock (by rw [hcl, hlen]; omega) ⟨ho0, by rw [hlen]; omega⟩
    (by rw [hcl]; unfold Disjoint; omega) (by rw [hcnt']; omega)
    (by rw [hcnt', hlen]; omega) (by rw [hcnt', hcl]; unfold Disjoint; omega)
    (by rw [hcnt']; unfold Disjoint; omega) h0]

theorem decOf_set_out {γ : GlobalState} {hsd : Int} (blk : DecoderBlock γ hsd) {a : Nat} {v : Int}
    (ha : a < hsd.toNat ∨ hsd.toNat + 296 ≤ a) :
    decOf (withMemory γ ((memory γ).set a v)) hsd = decOf γ hsd := by
  have fit := blk.2.2.2; rw [decSize] at fit
  have h0 := blk.2.1
  unfold decOf
  congr 1
  simp only [region, memory_withMemory]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_set]
  split
  · split
    · rename_i h1 h2; rw [decSize] at h1; omega
    · rfl
  · rfl

theorem poll_final {γ : GlobalState} {hsd os : Int} (blk : DecoderBlock γ hsd)
    (hos : os.toNat < hsd.toNat ∨ hsd.toNat + 296 ≤ os.toNat) {d : Dec}
    (hl : d.input.length = 32 ∧ d.window.length = 256) (buf : Int) (p : List Int) :
    withMemory (withMemory γ ((memory γ).set os.toNat 0))
        (emitBytes (putDecMem (memory (withMemory γ ((memory γ).set os.toNat 0))) hsd d) buf os p) =
      withMemory γ (emitBytes ((putDecMem (memory γ) hsd d).set os.toNat 0) buf os p) := by
  have fit := blk.2.2.2; rw [decSize] at fit
  rw [withMemory_withMemory, memory_withMemory, putDecMem, putDecMem,
    set_writeBlock (by rw [dec_cells_length, hl.1, hl.2]; simpa using fit)
      (by rw [dec_cells_length, hl.1, hl.2]; omega)]

open DecoderModel in
theorem decoderPoll_wp : ProcWp CT DecoderPoll.contract PT "heatshrink_decoder_poll" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [DecoderPoll.contract, ReturnSpec.toContract, DecoderPoll.spec, returning_pre] at hpre ⊢
  split at hpre
  · rename_i hsd buf bufSize os
    obtain ⟨⟨blk, hwf⟩, hb1, ho1, ⟨hb0, hbs0, hbfit⟩, ⟨ho0, -, hofit⟩, ⟨hbs, hbs'⟩, hdis⟩ := hpre
    simp only [PairwiseDisjoint, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Disjoint, decSize] at hdis
    simp only [Int.toNat_one] at hofit
    have h0 := blk.2.1
    have h1 := blk.1
    have hfit : hsd.toNat + 296 ≤ (memory γ).length := by
      have := blk.2.2.2; rw [decSize] at this; simpa using this
    -- the state after the counter reset
    obtain ⟨γ0, hγ0⟩ : ∃ γ0, γ0 = withMemory γ ((memory γ).set os.toNat 0) := ⟨_, rfl⟩
    have hM0 : (memory γ0).length = (memory γ).length := by rw [hγ0, memory_withMemory, List.length_set]
    have blk0 : DecoderBlock γ0 hsd := ⟨blk.1, blk.2.1, blk.2.2.1, by rw [hM0]; exact blk.2.2.2⟩
    have hd0 : decOf γ0 hsd = decOf γ hsd := by rw [hγ0]; exact decOf_set_out blk (by omega)
    have hc00 : cell γ0 os = 0 := by
      rw [hγ0]; simp only [cell, memory_withMemory, List.getD_eq_getElem?_getD]
      rw [List.getElem?_set_self (by omega)]; rfl
    have hO : OutOK γ0 hsd buf bufSize os :=
      ⟨blk0, ho0, by rw [hM0]; exact hofit, hb0, by rw [hM0]; exact hbfit, hbs0, hbs', by omega,
        by omega, hdis.1.1, hdis.1.2, hdis.2.1⟩
    have hl0 : (decOf γ hsd).input.length = 32 ∧ (decOf γ hsd).window.length = 256 :=
      ⟨(decOf_lengths blk).1, (decOf_lengths blk).2.1⟩
    have hLm : (γ.arrs "mem").length = (memory γ).length := rfl
    simp only [heatshrink_decoder_poll, heatshrink_decoder_pollBody]
    wp_if hg
    · exfalso; omega
    · refine WpD.skip_seq ?_
      refine store_seq_g (i := os) (v := 0) (by wp_eval) (by wp_eval) (by omega) (by lenb hLm)
        (by exact (glob_put (withMemory_self γ).symm).trans hγ0.symm) ?_
      refine at_state fun σL hσL => ?_
      have hLg : σL.glob = γ0 := by rw [hσL]
      have hLh : σL.loc "hsd" = hsd := by rw [hσL]; wp_eval
      have hLb : σL.loc "out_buf" = buf := by rw [hσL]; wp_eval
      have hLbs : σL.loc "out_buf_size" = bufSize := by rw [hσL]; wp_eval
      have hLo : σL.loc "output_size" = os := by rw [hσL]; wp_eval
      wp_while_framed (fun τ => ∃ (d : Dec) (p : List Int),
        τ.glob = putDec (withMemory γ0 (emitBytes (memory γ0) buf os p)) hsd d ∧ DecWf d ∧
        p.length ≤ bufSize ∧
        ∀ fin fp r, DecRun bufSize d p fin fp r → DecRun bufSize (decOf γ hsd) [] fin fp r)
      case init =>
        refine ⟨decOf γ hsd, [], ?_, hwf, by simp; omega, fun _ _ _ h => h⟩
        rw [hLg]; simp only [emitBytes, withMemory_self]; rw [← hd0, putDec_decOf blk0]
      case guard => intro τ _ _; exact ⟨_, rfl⟩
      case exit => intro τ _ _ hb; simp [evalBExpr] at hb
      case body =>
        intro τ ⟨d, p, hgd, hwfd, hpl, hrun⟩ hA _
        have hh : τ.loc "hsd" = hsd := by rw [hA.loc "hsd" rfl]; exact hLh
        have hbb : τ.loc "out_buf" = buf := by rw [hA.loc "out_buf" rfl]; exact hLb
        have hbs2 : τ.loc "out_buf_size" = bufSize := by rw [hA.loc "out_buf_size" rfl]; exact hLbs
        have hoo : τ.loc "output_size" = os := by rw [hA.loc "output_size" rfl]; exact hLo
        have hld : d.input.length = 32 ∧ d.window.length = 256 := ⟨hwfd.1, hwfd.2.1⟩
        have blkp := out_block hO (p := p)
        obtain ⟨hLd, g0, g0', g1, g2, g3, g4, g5, g6, g7⟩ := dec_fields hgd blkp hld
        have hLd' : (τ.glob.arrs "mem").length = (memory γ).length := by
          rw [hLd, memory_withMemory, emitBytes_length, hM0]
        have hcellp := out_cell hO (p := p) (by omega) hld
        refine WpD.lassign_seq (v := d.state) (by wp_eval_omega [hh, g5, hLd']) ?_
        have hGl : (memory (putDec (withMemory γ0 (emitBytes (memory γ0) buf os p)) hsd d)).length =
            (memory γ).length := by
          rw [putDec_length blkp hld, memory_withMemory, emitBytes_length, hM0]
        have hGblk : DecoderBlock (putDec (withMemory γ0 (emitBytes (memory γ0) buf os p)) hsd d) hsd :=
          ⟨blk.1, blk.2.1, blk.2.2.1, by rw [hGl]; exact blk.2.2.2⟩
        have hGdec : decOf (putDec (withMemory γ0 (emitBytes (memory γ0) buf os p)) hsd d) hsd = d :=
          decOf_putDec blkp hld.1 hld.2
        have hGready : DecoderReady (putDec (withMemory γ0 (emitBytes (memory γ0) buf os p)) hsd d) hsd :=
          ⟨hGblk, by rw [hGdec]; exact hwfd⟩
        have hGcell : cell (putDec (withMemory γ0 (emitBytes (memory γ0) buf os p)) hsd d) os = p.length := by
          rw [hcellp, hc00]; simp
        have hGout : DecoderOutputReady (putDec (withMemory γ0 (emitBytes (memory γ0) buf os p)) hsd d) hsd
            buf bufSize os := by
          refine ⟨hGready, ⟨⟨hb0, hbs0, by rw [hGl]; exact hbfit⟩, ⟨ho0, by omega, by rw [hGl]; simpa using hofit⟩,
            ⟨hbs, hbs'⟩, ?_⟩, by rw [hGcell]; omega, by rw [hGcell]; omega⟩
          simp only [PairwiseDisjoint, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
            forall_eq, Disjoint, decSize]
          exact ⟨⟨hdis.1.1, hdis.1.2⟩, hdis.2.1, fun _ h => h.elim, trivial⟩
        have hst := hwfd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine WpD.seq (fun τ' => τ'.loc "in_state" = d.state ∧ τ'.loc "hsd" = hsd ∧
          τ'.loc "output_size" = os ∧ τ'.loc "out_buf_size" = bufSize ∧
          ∃ next d1 bytes, decStep d p.length bufSize = some (next, d1, bytes) ∧ τ'.loc "next" = next ∧
            τ'.glob = putDec (withMemory γ0 (emitBytes (memory γ0) buf os (p ++ bytes))) hsd d1 ∧
            (d1.input.length = 32 ∧ d1.window.length = 256)) ?_ ?_
        · wp_if hs0
          · have hsk : d.state = 0 := by simpa using hs0
            have hds : decStep d p.length bufSize = some ((stTagBit d).1, (stTagBit d).2, []) := by
              simp [decStep, Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
                Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF, hsk]
            obtain ⟨hw1, -, -⟩ := decStep_wf hwfd ⟨by omega, hpl⟩ ⟨hbs, hbs'⟩ hds
            refine WpD.lcall_returning (vs := [hsd]) rfl (by wp_eval [hh]) rfl rfl
              (by simp only [DecoderStTagBit.spec, updLocal_glob, hgd]; exact hGready) ?_
            intro v γ' hpost
            simp only [DecoderStTagBit.spec, updLocal_glob, hgd, hGdec] at hpost
            obtain ⟨hv, hγ'⟩ := hpost
            refine ⟨by wp_eval, by wp_eval [hh], by wp_eval [hoo], by wp_eval [hbs2], _, _, _, hds,
              by wp_eval [hv], ?_, ⟨hw1.1, hw1.2.1⟩⟩
            dsimp only; rw [hγ', putDec_putDec (d1 := (stTagBit d).2) blkp hld ⟨hw1.1, hw1.2.1⟩]; simp
          · wp_if hs1
            · have hsk : d.state = 1 := by simpa using hs1
              have hds : decStep d p.length bufSize = some ((stYieldLiteral d p.length bufSize).1, (stYieldLiteral d p.length bufSize).2.1, (stYieldLiteral d p.length bufSize).2.2) := by
                simp [decStep, Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
                  Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF, hsk]
              obtain ⟨hw1, hb1, -⟩ := decStep_wf hwfd ⟨by omega, hpl⟩ ⟨hbs, hbs'⟩ hds
              refine WpD.lcall_returning (vs := [hsd, buf, bufSize, os]) rfl (by wp_eval [hh, hbb, hbs2, hoo]) rfl rfl
                (by simp only [DecoderStYieldLiteral.spec, updLocal_glob, hgd]; exact hGout) ?_
              intro v γ' hpost
              simp only [DecoderStYieldLiteral.spec, updLocal_glob, hgd, hGdec, hGcell] at hpost
              obtain ⟨hv, hγ'⟩ := hpost
              refine ⟨by wp_eval, by wp_eval [hh], by wp_eval [hoo], by wp_eval [hbs2], _, _, _, hds,
                by wp_eval [hv], ?_, ⟨hw1.1, hw1.2.1⟩⟩
              dsimp only; rw [hγ', out_step (d1 := (stYieldLiteral d p.length bufSize).2.1) (bytes := (stYieldLiteral d p.length bufSize).2.2) hO (by rw [hc00]; omega) hld ⟨hw1.1, hw1.2.1⟩]; try simp
            · wp_if hs2
              · exfalso; simp only [Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
                  Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF] at hst; (try simp at hs2); omega
              · wp_if hs3
                · have hsk : d.state = 3 := by simpa using hs3
                  have hds : decStep d p.length bufSize = some ((stBackrefIndexLsb d).1, (stBackrefIndexLsb d).2, []) := by
                    simp [decStep, Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
                      Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF, hsk]
                  obtain ⟨hw1, -, -⟩ := decStep_wf hwfd ⟨by omega, hpl⟩ ⟨hbs, hbs'⟩ hds
                  refine WpD.lcall_returning (vs := [hsd]) rfl (by wp_eval [hh]) rfl rfl
                    (by simp only [DecoderStBackrefIndexLsb.spec, updLocal_glob, hgd]; exact hGready) ?_
                  intro v γ' hpost
                  simp only [DecoderStBackrefIndexLsb.spec, updLocal_glob, hgd, hGdec] at hpost
                  obtain ⟨hv, hγ'⟩ := hpost
                  refine ⟨by wp_eval, by wp_eval [hh], by wp_eval [hoo], by wp_eval [hbs2], _, _, _, hds,
                    by wp_eval [hv], ?_, ⟨hw1.1, hw1.2.1⟩⟩
                  dsimp only; rw [hγ', putDec_putDec (d1 := (stBackrefIndexLsb d).2) blkp hld ⟨hw1.1, hw1.2.1⟩]; simp
                · wp_if hs4
                  · exfalso; simp only [Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
                      Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF] at hst; (try simp at hs4); omega
                  · wp_if hs5
                    · have hsk : d.state = 5 := by simpa using hs5
                      have hds : decStep d p.length bufSize = some ((stBackrefCountLsb d).1, (stBackrefCountLsb d).2, []) := by
                        simp [decStep, Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
                          Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF, hsk]
                      obtain ⟨hw1, -, -⟩ := decStep_wf hwfd ⟨by omega, hpl⟩ ⟨hbs, hbs'⟩ hds
                      refine WpD.lcall_returning (vs := [hsd]) rfl (by wp_eval [hh]) rfl rfl
                        (by simp only [DecoderStBackrefCountLsb.spec, updLocal_glob, hgd]; exact hGready) ?_
                      intro v γ' hpost
                      simp only [DecoderStBackrefCountLsb.spec, updLocal_glob, hgd, hGdec] at hpost
                      obtain ⟨hv, hγ'⟩ := hpost
                      refine ⟨by wp_eval, by wp_eval [hh], by wp_eval [hoo], by wp_eval [hbs2], _, _, _, hds,
                        by wp_eval [hv], ?_, ⟨hw1.1, hw1.2.1⟩⟩
                      dsimp only; rw [hγ', putDec_putDec (d1 := (stBackrefCountLsb d).2) blkp hld ⟨hw1.1, hw1.2.1⟩]; simp
                    · wp_if hs6
                      · have hsk : d.state = 6 := by simpa using hs6
                        have hds : decStep d p.length bufSize = some ((stYieldBackref d p.length bufSize).1, (stYieldBackref d p.length bufSize).2.1, (stYieldBackref d p.length bufSize).2.2) := by
                          simp [decStep, Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
                            Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF, hsk]
                        obtain ⟨hw1, hb1, -⟩ := decStep_wf hwfd ⟨by omega, hpl⟩ ⟨hbs, hbs'⟩ hds
                        refine WpD.lcall_returning (vs := [hsd, buf, bufSize, os]) rfl (by wp_eval [hh, hbb, hbs2, hoo]) rfl rfl
                          (by simp only [DecoderStYieldBackref.spec, updLocal_glob, hgd]; exact hGout) ?_
                        intro v γ' hpost
                        simp only [DecoderStYieldBackref.spec, updLocal_glob, hgd, hGdec, hGcell] at hpost
                        obtain ⟨hv, hγ'⟩ := hpost
                        refine ⟨by wp_eval, by wp_eval [hh], by wp_eval [hoo], by wp_eval [hbs2], _, _, _, hds,
                          by wp_eval [hv], ?_, ⟨hw1.1, hw1.2.1⟩⟩
                        dsimp only; rw [hγ', out_step (d1 := (stYieldBackref d p.length bufSize).2.1) (bytes := (stYieldBackref d p.length bufSize).2.2) hO (by rw [hc00]; omega) hld ⟨hw1.1, hw1.2.1⟩]; try simp
                      · exfalso; simp only [Decoder.TAG_BIT, Decoder.YIELD_LITERAL, Decoder.BACKREF_INDEX_LSB,
                          Decoder.BACKREF_COUNT_LSB, Decoder.YIELD_BACKREF] at hst
                        (try simp at hs0 hs1 hs3 hs5 hs6); omega
        · rintro τ' ⟨hin, hh', hoo', hbs3, next, d1, bytes, hds, hnx, hg', hl1⟩
          obtain ⟨hw1, hb1, -⟩ := decStep_wf hwfd ⟨by omega, hpl⟩ ⟨hbs, hbs'⟩ hds
          have blk1 := out_block hO (p := p ++ bytes)
          have hpb : cell γ0 os + ((p ++ bytes).length : Int) ≤ bufSize := by
            rw [hc00]; simp only [List.length_append]; push_cast; omega
          obtain ⟨hL1, e0, e0', e1, e2, e3, e4, e5, e6, e7⟩ := dec_fields hg' blk1 hl1
          have hL1' : (τ'.glob.arrs "mem").length = (memory γ).length := by
            rw [hL1, memory_withMemory, emitBytes_length, hM0]
          refine store_seq_g (i := hsd + 5) (v := BV.norm 8 next) (by wp_eval [hh'])
            (by wp_eval [hnx, bvN_def]) (by omega) (by lenb hL1')
            (dec_st (d := d1) (d' := { d1 with state := BV.norm 8 next }) hg' blk1 hl1 5 (by omega) (by omega)
              (dec_set_5 _ _)) ?_
          have hl2 : ({ d1 with state := BV.norm 8 next } : Dec).input.length = 32 ∧
              ({ d1 with state := BV.norm 8 next } : Dec).window.length = 256 := hl1
          obtain ⟨hL2, a0, a0', a1, a2, a3, a4, a5, a6, a7⟩ := dec_fields (d := { d1 with state := BV.norm 8 next }) rfl blk1 hl2
          have hcell2 := out_cell hO hpb hl2
          rw [hc00, Int.zero_add] at hcell2
          have hfin := out_final hO hpb hl2
          rw [hγ0, poll_final blk (by omega) hl2] at hfin
          rw [← hγ0] at hfin
          wp_if hsame
          · simp only [hh', hin, a5] at hsame
            have hsame' : BV.norm 8 next = d.state := hsame.2
            have hrun' := hrun _ _ _ (DecRun.stop hds hsame')
            have hrd : ((putDec (withMemory γ0 (emitBytes (memory γ0) buf os (p ++ bytes))) hsd
                { d1 with state := BV.norm 8 next }).arrs "mem")[os.toNat]?.getD 0 = ((p ++ bytes).length : Int) := by
              simpa [cell, memory] using hcell2
            have hlb : ((p ++ bytes).length : Int) ≤ bufSize := by simp only [List.length_append]; push_cast; omega
            wp_if hfull
            · simp only [hoo', hbs3, hrd] at hfull
              rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hfull
              rw [if_pos hfull.2] at hrun'
              refine retv_seq rfl ?_
              wp_eval
              exact ⟨_, _, hrun', hfin⟩
            · simp only [hoo', hbs3, hrd] at hfull
              rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hfull
              rw [if_neg hfull.2] at hrun'
              refine WpD.skip_seq ?_
              refine WpD.retv rfl ?_
              wp_eval
              exact ⟨_, _, hrun', hfin⟩
            · have hL2' : ((putDec (withMemory γ0 (emitBytes (memory γ0) buf os (p ++ bytes))) hsd
                  { d1 with state := BV.norm 8 next }).arrs "mem").length = (memory γ).length := by
                rw [hL2, memory_withMemory, emitBytes_length, hM0]
              first | omega | (wp_eval [hoo', hL2']; omega)
          · refine WpD.skip ?_
            simp only [hh', hin, a5] at hsame
            exact ⟨{ d1 with state := BV.norm 8 next }, p ++ bytes, rfl, hw1,
              by simp only [List.length_append]; omega,
              fun fin fp r h => hrun _ _ _ (DecRun.step hds hsame.2 h)⟩
          · have hL2' : ((putDec (withMemory γ0 (emitBytes (memory γ0) buf os (p ++ bytes))) hsd
                { d1 with state := BV.norm 8 next }).arrs "mem").length = (memory γ).length := by
              rw [hL2, memory_withMemory, emitBytes_length, hM0]
            first | omega | (wp_eval [hh', hL2']; omega)
  · exact hpre.elim

end HS

theorem heatshrink_heatshrink_decoder_poll_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.DecoderPoll.contract Heatshrink.Specs.library.table "heatshrink_decoder_poll" :=
  HS.decoderPoll_wp
