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

theorem dec_cell_window (d : Dec) (hi : d.input.length = 32) (j : Nat) (hj : j < d.window.length) :
    d.cells[40 + j]?.getD 0 = d.window[j]?.getD 0 := by
  simp only [Dec.cells, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp [hi]; congr 2; omega

theorem dec_set_2 (d : Dec) (v : Int) : { d with outputCount := v }.cells = d.cells.set 2 v := by
  simp [Dec.cells]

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

theorem dec_rd_window {g γ : GlobalState} {hsd : Int} {d : Dec} (hg : g = putDec γ hsd d)
    (blk : DecoderBlock γ hsd) (hl : d.input.length = 32 ∧ d.window.length = 256)
    {j : Int} (hj0 : 0 ≤ j) (hj : j < 256) :
    (g.arrs "mem")[(hsd + 40 + j).toNat]?.getD 0 = d.window[j.toNat]?.getD 0 := by
  have := dec_rd hg blk hl (40 + j.toNat) (by omega)
  rw [show hsd + ((40 + j.toNat : Nat) : Int) = hsd + 40 + j by omega,
    dec_cell_window d hl.1 j.toNat (by omega)] at this
  exact this

theorem and255_lt (x : Int) : (((x % 4294967296).toNat &&& 255 : Nat) : Int) < 256 := by
  have := Nat.and_le_right (n := (x % 4294967296).toNat) (m := 255); omega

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

theorem out_push {γ : GlobalState} {hsd buf bufSize os : Int} (h : OutOK γ hsd buf bufSize os)
    {p : List Int} (hp : cell γ os + p.length + 1 ≤ bufSize) {d : Dec}
    (hl : d.input.length = 32 ∧ d.window.length = 256) (c : Int) :
    withMemory (putDec (withMemory γ (emitBytes (memory γ) buf os p)) hsd d)
      (emitByte (memory (putDec (withMemory γ (emitBytes (memory γ) buf os p)) hsd d)) buf os c) =
    putDec (withMemory γ (emitBytes (memory γ) buf os (p ++ [c]))) hsd d := by
  obtain ⟨hlen, hcnt, -⟩ := out_emit h (p := p) (by omega)
  have blk := h.blk
  have fit := blk.2.2.2; rw [decSize] at fit
  have h0 := blk.2.1
  have hc0 := h.hc0
  have hbfit := h.hbfit
  have hd1 := h.hd1; have hd2 := h.hd2; have hd3 := h.hd3
  have hofit := h.hofit; have ho0 := h.ho0; have hb0 := h.hb0; have hbs := h.hbs
  simp only [putDec, withMemory_withMemory, memory_withMemory, putDecMem, emitBytes_append]
  congr 1
  show emitBytes (writeBlock _ hsd d.cells) buf os [c] = _
  have hcl : d.cells.length = 296 := by rw [dec_cells_length, hl.1, hl.2]
  have hcnt' : List.getD (emitBytes (memory γ) buf os p) os.toNat 0 = cell γ os + p.length := hcnt
  rw [emitBytes_writeBlock (by rw [hcl, hlen]; omega) ⟨ho0, by rw [hlen]; omega⟩
    (by rw [hcl]; unfold Disjoint; omega) (by rw [hcnt']; simp; omega)
    (by rw [hcnt', hlen]; simp; omega) (by rw [hcnt', hcl]; unfold Disjoint; simp; omega)
    (by rw [hcnt']; unfold Disjoint; simp; omega) h0]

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

open DecoderModel in
theorem decoderStYieldBackref_wp :
    ProcWp CT DecoderStYieldBackref.contract PT "decoder_st_yield_backref" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [DecoderStYieldBackref.contract, ReturnSpec.toContract, DecoderStYieldBackref.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hsd buf bufSize os
    obtain ⟨⟨blk, hwf⟩, ⟨⟨hb0, hbs0, hbfit⟩, ⟨ho0, -, hofit⟩, ⟨hbs, hbs'⟩, hdis⟩, hc0, hcb⟩ := hpre
    simp only [PairwiseDisjoint, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Disjoint, decSize] at hdis
    simp only [Int.toNat_one] at hofit
    have hO : OutOK γ hsd buf bufSize os :=
      ⟨blk, ho0, hofit, hb0, hbfit, hbs0, hbs', hc0, hcb, hdis.1.1, hdis.1.2, hdis.2.1⟩
    have hl0 : (decOf γ hsd).input.length = 32 ∧ (decOf γ hsd).window.length = 256 :=
      ⟨(decOf_lengths blk).1, (decOf_lengths blk).2.1⟩
    have hg0 : γ = putDec γ hsd (decOf γ hsd) := (putDec_decOf blk).symm
    have h0 := blk.2.1
    have hfit : hsd.toNat + 296 ≤ (memory γ).length := by
      have := blk.2.2.2; rw [decSize] at this; simpa using this
    obtain ⟨hL, hf0, hf0', hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := dec_fields hg0 blk hl0
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hoc0, hoc1, -⟩ := hwf
    have hco : (γ.arrs "mem")[os.toNat]?.getD 0 = cell γ os := by simp [cell, memory]
    have hLm : (γ.arrs "mem").length = (memory γ).length := rfl
    have hroom : (bufSize - cell γ os) % 18446744073709551616 = bufSize - cell γ os :=
      Int.emod_eq_of_lt (by omega) (by omega)
    simp only [decoder_st_yield_backref, decoder_st_yield_backrefBody]
    refine WpD.lassign_seq (v := bufSize - cell γ os) (by wp_eval_omega [hco, hLm, hroom]) ?_
    have hroomM : BV.binaryTotal 64 .sub bufSize (cell γ os) = bufSize - cell γ os := by
      rw [bvT_sub]; exact hroom
    have hult0 : BV.relation 64 .ult 0 (bufSize - cell γ os) = decide (0 < bufSize - cell γ os) := by
      rw [bvR_ult]; simp only [Int.reducePow, Int.zero_emod, hroom]
    wp_if hpos
    · have hR : 0 < bufSize - cell γ os := by
        simp only [Int.zero_emod, hroom] at hpos; omega
      refine WpD.seq_assoc ?_
      refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
      have hult1 : BV.relation 64 .ult (decOf γ hsd).outputCount (bufSize - cell γ os) =
          decide ((decOf γ hsd).outputCount < bufSize - cell γ os) := by
        rw [bvR_ult, Int.emod_eq_of_lt (by omega) (by simp only [Int.reducePow]; omega),
          Int.emod_eq_of_lt (by omega) (by simp only [Int.reducePow]; omega)]
      obtain ⟨n, hn⟩ : ∃ n : Int, n = if BV.relation 64 .ult (decOf γ hsd).outputCount (bufSize - cell γ os)
          then (decOf γ hsd).outputCount else bufSize - cell γ os := ⟨_, rfl⟩
      have hnr : 0 ≤ n ∧ n ≤ (decOf γ hsd).outputCount ∧ n ≤ bufSize - cell γ os := by
        rw [hn, hult1]; split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
      refine WpD.seq_assoc ?_
      refine WpD.seq (fun τ => τ.glob = γ ∧ τ.loc "count" = n ∧ τ.loc "i" = 0 ∧ τ.loc "hsd" = hsd ∧
        τ.loc "buf" = buf ∧ τ.loc "buf_size" = bufSize ∧ τ.loc "output_size" = os) ?_ ?_
      · wp_if hult
        · refine WpD.lassign (v := (decOf γ hsd).outputCount) (by wp_eval_omega [hf2, hLm]) ?_
          wp_eval
          rw [hn, if_pos (by rw [hult1]; simp only [hf2] at hult; simpa [Int.emod_eq_of_lt hoc0 (by omega : (decOf γ hsd).outputCount < 18446744073709551616), hroom] using hult.2)]
        · refine WpD.skip ?_
          wp_eval
          rw [hn, if_neg (by rw [hult1]; simp only [hf2] at hult; simpa [Int.emod_eq_of_lt hoc0 (by omega : (decOf γ hsd).outputCount < 18446744073709551616), hroom] using hult.2)]
        · first | omega | (wp_eval; omega)
      rintro τ0 ⟨hτg, hτc, hτi, hτh, hτb, hτbs, hτo⟩
      have hτL : (τ0.glob.arrs "mem").length = (memory γ).length := by rw [hτg]; rfl
      have hτm3 : (τ0.glob.arrs "mem")[(hsd + 3).toNat]?.getD 0 = (decOf γ hsd).outputIndex := by
        rw [hτg]; exact hf3
      refine WpD.seq_assoc ?_
      refine WpD.lassign_seq (v := 255) (by wp_eval) ?_
      refine WpD.seq_assoc ?_
      refine WpD.lassign_seq (v := (decOf γ hsd).outputIndex) (by wp_eval_omega [hτh, hτm3, hτL]) ?_
      refine WpD.seq_assoc ?_
      refine at_state fun σL hσL => ?_
      have hLc : σL.loc "count" = n := by rw [hσL]; wp_eval [hτc]
      have hLh : σL.loc "hsd" = hsd := by rw [hσL]; wp_eval [hτh]
      have hLb : σL.loc "buf" = buf := by rw [hσL]; wp_eval [hτb]
      have hLbs : σL.loc "buf_size" = bufSize := by rw [hσL]; wp_eval [hτbs]
      have hLo : σL.loc "output_size" = os := by rw [hσL]; wp_eval [hτo]
      have hLm' : σL.loc "mask" = 255 := by rw [hσL]; wp_eval
      have hLn : σL.loc "neg_offset" = (decOf γ hsd).outputIndex := by rw [hσL]; wp_eval
      have hLi : σL.loc "i" = 0 := by rw [hσL]; wp_eval [hτi]
      have hLg : σL.glob = γ := by rw [hσL]; exact hτg
      wp_while_framed (fun τ => ∃ (j : Nat) (dj : Dec) (pj : List Int),
        τ.glob = putDec (withMemory γ (emitBytes (memory γ) buf os pj)) hsd dj ∧
        (dj.input.length = 32 ∧ dj.window.length = 256) ∧
        dj.outputIndex = (decOf γ hsd).outputIndex ∧ dj.outputCount = (decOf γ hsd).outputCount ∧
        pj.length = j ∧ j ≤ n.toNat ∧ τ.loc "i" = j ∧
        backrefLoop (n.toNat - j) dj pj = backrefLoop n.toNat (decOf γ hsd) [])
      case init =>
        refine ⟨0, decOf γ hsd, [], ?_, hl0, rfl, rfl, rfl, by omega, hLi, by simp⟩
        rw [hLg]; simp only [emitBytes, withMemory_self]; exact hg0
      case guard => intro τ _ _; exact ⟨_, rfl⟩
      case body =>
        intro τ ⟨j, dj, pj, hgj, hlj, hoij, hocj, hpl, hjn, hij, heq⟩ hA hb
        have hc : τ.loc "count" = n := by rw [hA.loc "count" rfl]; exact hLc
        have hh : τ.loc "hsd" = hsd := by rw [hA.loc "hsd" rfl]; exact hLh
        have hbb : τ.loc "buf" = buf := by rw [hA.loc "buf" rfl]; exact hLb
        have hbs2 : τ.loc "buf_size" = bufSize := by rw [hA.loc "buf_size" rfl]; exact hLbs
        have hoo : τ.loc "output_size" = os := by rw [hA.loc "output_size" rfl]; exact hLo
        have hmk : τ.loc "mask" = 255 := by rw [hA.loc "mask" rfl]; exact hLm'
        have hng : τ.loc "neg_offset" = (decOf γ hsd).outputIndex := by rw [hA.loc "neg_offset" rfl]; exact hLn
        wp_eval [hij, hc] at hb
        have hjlt : (j : Int) < n := by
          rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hb; exact hb
        obtain ⟨k, hk⟩ : ∃ k, n.toNat - j = k + 1 := ⟨n.toNat - j - 1, by omega⟩
        rw [hk] at heq
        have blkj := out_block hO (p := pj)
        obtain ⟨hLj, g0, g0', g1, g2, g3, g4, g5, g6, g7⟩ := dec_fields hgj blkj hlj
        have hF1 := and255_lt (dj.headIndex - (decOf γ hsd).outputIndex)
        have hF2 := and255_lt ((dj.headIndex - (decOf γ hsd).outputIndex) % 4294967296)
        have hfrom : 0 ≤ BV.binaryTotal 32 .and (BV.binaryTotal 32 .sub dj.headIndex dj.outputIndex) 255 ∧
            BV.binaryTotal 32 .and (BV.binaryTotal 32 .sub dj.headIndex dj.outputIndex) 255 < 256 := by
          rw [bvT_and]; constructor
          · omega
          · have := Nat.and_le_right (n := ((BV.binaryTotal 32 .sub dj.headIndex dj.outputIndex) % 2 ^ 32).toNat)
              (m := (255 % 2 ^ 32 : Int).toNat)
            simp only [Int.reducePow, Int.reduceMod, Int.reduceToNat] at this ⊢; omega
        have hrw := dec_rd_window hgj blkj hlj hfrom.1 hfrom.2
        rw [hoij] at hrw
        wp_eval [bvT_and, bvT_sub] at hrw
        obtain ⟨cv, hcv⟩ : ∃ cv, cv = BV.norm 8 (dj.window.getD (BV.binaryTotal 32 .and (BV.binaryTotal 32 .sub dj.headIndex dj.outputIndex) 255).toNat 0) := ⟨_, rfl⟩
        refine WpD.lassign_seq (v := cv) ?_ ?_
        · rw [hcv]
          have hLj' : (τ.glob.arrs "mem").length = (memory γ).length := by
            rw [hLj, memory_withMemory, emitBytes_length]
          wp_eval [hh, hng, hmk, g4]
          refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
          rw [hrw]; wp_eval [bvN_def, bvT_and, bvT_sub, hoij]
        have hpj : cell γ os + pj.length + 1 ≤ bufSize := by omega
        have hcell := out_cell hO (p := pj) (by omega) hlj
        have hlenj : (memory (putDec (withMemory γ (emitBytes (memory γ) buf os pj)) hsd dj)).length =
            (memory γ).length := by
          rw [putDec_length blkj hlj, memory_withMemory, emitBytes_length]
        refine WpD.seq_wp (WpD.call_void (vs := [hsd, buf, bufSize, os, cv]) rfl
          (by wp_eval [hh, hbb, hbs2, hoo]) rfl rfl ?_ ?_)
        · show DecoderPushByte.spec.pre _ (τ.updLocal "c" cv).glob
          simp only [updLocal_glob, hgj, DecoderPushByte.spec]
          refine ⟨⟨ho0, by omega, by rw [hlenj]; omega⟩, by rw [hcell]; omega, by rw [hcell]; omega,
            by omega, by rw [hcell, hlenj]; omega⟩
        · intro γ1 hγ1
          simp only [DecoderPushByte.spec, updLocal_glob, hgj] at hγ1
          rw [out_push hO hpj hlj cv] at hγ1
          have blk1 := out_block hO (p := pj ++ [cv])
          obtain ⟨hL1, e0, e0', e1, e2, e3, e4, e5, e6, e7⟩ := dec_fields hγ1 blk1 hlj
          have hL1' : (γ1.arrs "mem").length = (memory γ).length := by
            rw [hL1, memory_withMemory, emitBytes_length]
          have hto : 0 ≤ BV.binaryTotal 32 .and dj.headIndex 255 ∧ BV.binaryTotal 32 .and dj.headIndex 255 < 256 := by
            rw [bvT_and]; simp only [Int.reducePow]; exact ⟨by omega, and255_lt _⟩
          obtain ⟨da, hda⟩ : ∃ da : Dec, da = { dj with window := dj.window.set (BV.binaryTotal 32 .and dj.headIndex 255).toNat cv } := ⟨_, rfl⟩
          have hla : da.input.length = 32 ∧ da.window.length = 256 := by rw [hda]; simpa using hlj
          refine store_seq_g (i := hsd + 40 + BV.binaryTotal 32 .and dj.headIndex 255) (v := cv)
            (by wp_eval_omega [hh, hmk, e4, bvT_and, hL1']) (by wp_eval) (by omega) (by lenb hL1')
            (dec_st (d := dj) (d' := da) hγ1 blk1 hlj (40 + (BV.binaryTotal 32 .and dj.headIndex 255).toNat)
              (by omega) (by omega) (by rw [hda]; exact dec_set_window _ hlj.1 _ (by omega) _)) ?_
          obtain ⟨hLa, a0, a0', a1, a2, a3, a4, a5, a6, a7⟩ := dec_fields (d := da) rfl blk1 hla
          have ha4 : da.headIndex = dj.headIndex := by rw [hda]
          have hLa' : ((putDec (withMemory γ (emitBytes (memory γ) buf os (pj ++ [cv]))) hsd da).arrs "mem").length = (memory γ).length := by
            rw [hLa, memory_withMemory, emitBytes_length]
          refine store_seq_g (i := hsd + 4) (v := BV.binaryTotal 16 .add dj.headIndex 1)
            (by wp_eval [hh]) (by wp_eval_omega [hh, a4, ha4, bvT_add, hLa']) (by omega) (by lenb hLa')
            (dec_st (d := da) (d' := { da with headIndex := BV.binaryTotal 16 .add dj.headIndex 1 }) rfl blk1 hla 4
              (by omega) (by omega) (dec_set_4 _ _)) ?_
          refine WpD.lassign (v := (j : Int) + 1) (by wp_eval [hij]; omega) ?_
          refine ⟨j + 1, { da with headIndex := BV.binaryTotal 16 .add dj.headIndex 1 }, pj ++ [cv], rfl, hla,
            by rw [hda]; exact hoij, by rw [hda]; exact hocj, by simp [hpl], by omega,
            by simp only [updLocal_loc, Lib.upd_apply, if_pos]; push_cast; rfl, ?_⟩
          simp only [backrefLoop] at heq
          rw [show n.toNat - (j + 1) = k by omega, hda, hcv]
          exact heq
      case exit =>
        intro τ ⟨j, dj, pj, hgj, hlj, hoij, hocj, hpl, hjn, hij, heq⟩ hA hb
        have hc : τ.loc "count" = n := by rw [hA.loc "count" rfl]; exact hLc
        have hh : τ.loc "hsd" = hsd := by rw [hA.loc "hsd" rfl]; exact hLh
        wp_eval [hij, hc] at hb
        have hjeq : (j : Int) = n := by
          rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hb; omega
        rw [show n.toNat - j = 0 by omega] at heq
        simp only [backrefLoop] at heq
        have blkj := out_block hO (p := pj)
        obtain ⟨hLj, g0, g0', g1, g2, g3, g4, g5, g6, g7⟩ := dec_fields hgj blkj hlj
        have hLj' : (τ.glob.arrs "mem").length = (memory γ).length := by
          rw [hLj, memory_withMemory, emitBytes_length]
        refine WpD.seq_assoc ?_
        obtain ⟨da, hda⟩ : ∃ da : Dec, da = { dj with outputCount := BV.binaryTotal 16 .sub (decOf γ hsd).outputCount n } := ⟨_, rfl⟩
        have hla : da.input.length = 32 ∧ da.window.length = 256 := by rw [hda]; exact hlj
        refine store_seq_g (i := hsd + 2) (v := BV.binaryTotal 16 .sub (decOf γ hsd).outputCount n)
          (by wp_eval [hh]) (by wp_eval_omega [hh, hc, g2, hocj, bvT_sub, hLj']) (by omega) (by lenb hLj')
          (dec_st (d := dj) (d' := da) hgj blkj hlj 2 (by omega) (by omega) (by rw [hda]; exact dec_set_2 _ _)) ?_
        obtain ⟨hLa, a0, a0', a1, a2, a3, a4, a5, a6, a7⟩ := dec_fields (d := da) rfl blkj hla
        have ha2 : da.outputCount = BV.binaryTotal 16 .sub (decOf γ hsd).outputCount n := by rw [hda]
        have hpn : cell γ os + pj.length ≤ bufSize := by omega
        have hfin := out_final hO hpn hla
        have hstep : stYieldBackref (decOf γ hsd) (cell γ os) bufSize =
            (if BV.binaryTotal 16 .sub (decOf γ hsd).outputCount n = 0 then Decoder.TAG_BIT
              else Decoder.YIELD_BACKREF, da, pj) := by
          simp only [stYieldBackref, hroomM, hult0, decide_eq_true_eq, if_pos hR, ← hn, ← heq, hda, hocj]
          split <;> rfl
        wp_if hz
        · refine retv_seq rfl ?_
          simp only [hh, a2, ha2] at hz
          wp_eval
          rw [hstep, if_pos hz.2]
          exact ⟨rfl, hfin⟩
        · refine WpD.skip_seq ?_
          refine WpD.retv rfl ?_
          simp only [hh, a2, ha2] at hz
          wp_eval
          rw [hstep, if_neg hz.2]
          exact ⟨rfl, hfin⟩
        · have hLa' : ((putDec (withMemory γ (emitBytes (memory γ) buf os pj)) hsd da).arrs "mem").length =
              (memory γ).length := by rw [hLa, memory_withMemory, emitBytes_length]
          first | omega | (wp_eval [hh, hLa']; omega)
    · refine WpD.skip_seq ?_
      refine WpD.retv rfl ?_
      wp_eval at hpos ⊢
      simp only [stYieldBackref, hroomM, hult0, decide_eq_true_eq]
      rw [if_neg (by omega)]
      exact ⟨rfl, by simp only [decoderOutputMemory, emitBytes, putDecMem_decOf blk, withMemory_self]⟩
  · exact hpre.elim

end HS

theorem heatshrink_decoder_st_yield_backref_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.DecoderStYieldBackref.contract Heatshrink.Specs.library.table "decoder_st_yield_backref" :=
  HS.decoderStYieldBackref_wp
