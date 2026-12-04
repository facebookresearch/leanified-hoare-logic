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

theorem enc_rd_out {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (a : Nat) (ha : a < hse.toNat ∨ hse.toNat + 1035 ≤ a) :
    (g.arrs "mem")[a]?.getD 0 = (memory γ)[a]?.getD 0 := by
  have fit := blk.2.2.2; rw [encSize] at fit
  rw [mem_of_glob hg, putEncMem]
  exact getD_writeBlock_outside (by rw [enc_cells_length, hl.1, hl.2]; simpa using fit)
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

theorem enc_set_1 (e : Enc) (v : Int) : { e with matchScanIndex := v }.cells = e.cells.set 1 v := by
  simp [Enc.cells]

theorem enc_set_2 (e : Enc) (v : Int) : { e with matchLength := v }.cells = e.cells.set 2 v := by
  simp [Enc.cells]

theorem enc_set_3 (e : Enc) (v : Int) : { e with matchPos := v }.cells = e.cells.set 3 v := by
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

theorem ex_restore_top (γ : GlobalState) (x : GVar) (v : Int) (M : List Int) :
    ({ vars := upd (withMemory (Globals.setVar γ x v) M).vars x (γ.vars x),
       arrs := (withMemory (Globals.setVar γ x v) M).arrs } : GlobalState) = withMemory γ M := by
  cases γ
  simp only [withMemory, Globals.putArr, Globals.setVar, GlobalState.mk.injEq, and_true]
  funext y
  simp only [upd]
  split <;> simp_all

theorem ex_getD_set (l : List Int) (i j : Nat) (v : Int) (hi : i < l.length) :
    (l.set i v)[j]?.getD 0 = if i = j then v else l[j]?.getD 0 := by
  rw [List.getElem?_set]; split <;> simp_all

theorem ex_region_set_above {γ γ' : GlobalState} {hse : Int} {i : Nat} {v : Int}
    (h0 : 0 ≤ hse) (hi : hse.toNat + 1035 ≤ i) :
    region (withMemory γ' ((memory γ).set i v)) hse Encoder.size = region γ hse Encoder.size := by
  unfold region
  rw [memory_withMemory, encSize]
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_set]
  split
  · rename_i hk
    split
    · omega
    · rfl
  · rfl

theorem ex_encOf_set_above {γ γ' : GlobalState} {hse : Int} {i : Nat} {v : Int}
    (h0 : 0 ≤ hse) (hi : hse.toNat + 1035 ≤ i) :
    encOf (withMemory γ' ((memory γ).set i v)) hse = encOf γ hse := by
  unfold encOf; rw [ex_region_set_above h0 hi]

theorem ex_putEncMem_set {m : List Int} {hse : Int} {e : Enc} {i : Nat} {v : Int}
    (hl : e.index.length = 512 ∧ e.buffer.length = 512) (fit : hse.toNat + 1035 ≤ m.length)
    (hi : hse.toNat + 1035 ≤ i) :
    putEncMem (m.set i v) hse e = (putEncMem m hse e).set i v := by
  unfold putEncMem
  rw [set_writeBlock (by rw [enc_cells_length, hl.1, hl.2]; omega)
    (by rw [enc_cells_length, hl.1, hl.2]; omega)]

theorem ex_updLocal_self (σ : State) (x : Var) : σ.updLocal x (σ.loc x) = σ := by
  cases σ
  simp only [State.updLocal, State.mk.injEq, true_and]
  funext y
  simp only [upd]
  split <;> simp_all

theorem ex_when_assign {F : ProcTable} {Γ : Contracts} {b : BExpr} {x : Var} {e : Expr} {c : Cmd}
    {Q : Exit → Prop} {σ : State} {bv : Bool} {v : Int}
    (hb : evalBExpr b σ = .ok bv) (h1 : bv = true → evalExpr e σ = .ok v)
    (h2 : bv = false → σ.loc x = v)
    (k : WpD F Γ c Q (σ.updLocal x v)) :
    WpD F Γ (.seq (.ite b (.lassign x e) .skip) c) Q σ := by
  refine WpD.seq_wp ?_
  cases bv
  · refine .ite_false hb (.skip ?_)
    have := ex_updLocal_self σ x
    rw [h2 rfl] at this
    rw [← this]; exact k
  · exact .ite_true hb (.lassign (h1 rfl) k)

theorem ex_ss_final {γ : GlobalState} {hse : Int} {e' : Enc} {w : Int}
    (blk : EncoderBlock γ hse) (hl : e'.index.length = 512 ∧ e'.buffer.length = 512)
    (hbt : hse + 1035 ≤ γ.vars "heap_top") (htop : (γ.vars "heap_top").toNat < (memory γ).length) :
    ({ vars := upd (putEnc (withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
          ((memory γ).set (γ.vars "heap_top").toNat w)) hse e').vars "heap_top" (γ.vars "heap_top"),
       arrs := (putEnc (withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
          ((memory γ).set (γ.vars "heap_top").toNat w)) hse e').arrs } : GlobalState) =
      withMemory γ (putEncMem ((memory γ).set (γ.vars "heap_top").toNat w) hse e') ∧
    AgreeBelow (putEncMem ((memory γ).set (γ.vars "heap_top").toNat w) hse e')
      (putEncMem (memory γ) hse e') (γ.vars "heap_top") := by
  have fit := blk.2.2.2; rw [encSize] at fit
  have h1 := blk.1
  refine ⟨?_, ?_⟩
  · rw [putEnc, memory_withMemory, withMemory_withMemory]
    exact ex_restore_top γ "heap_top" _ _
  · rw [ex_putEncMem_set hl (by omega) (by omega)]
    have hlen : (putEncMem (memory γ) hse e').length = (memory γ).length := by
      unfold putEncMem; rw [writeBlock_length (by rw [enc_cells_length, hl.1, hl.2]; omega)]
    refine ⟨by rw [List.length_set], fun a ha => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      ex_getD_set _ _ _ _ (by rw [hlen]; omega), if_neg (by omega)]

theorem encoderStStepSearch_wp :
    ProcWp CT EncoderStStepSearch.contract PT "encoder_st_step_search" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderStStepSearch.contract, ReturnSpec.toContract, EncoderStStepSearch.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hse
    obtain ⟨⟨blk, wf⟩, hsound, ⟨hcap, htop0, htop⟩, hbt⟩ := hpre
    have wf' := wf
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    rw [encSize] at hbt
    have hcap' : γ.vars "mem_cap" = ((memory γ).length : Int) := hcap
    obtain ⟨hlm, h0f, -, h1f, -⟩ := enc_fields hg0 blk hl
    obtain ⟨-, -, hbs, hin0, hin, hm0, hml0, -, hmsiI, -⟩ := wf
    clear hl0
    simp only [encoder_st_step_search, encoder_st_step_searchBody]
    wp_call
    case pre => simp [EncoderGetInputBufferSize.spec]
    case post =>
    intro v γ' h
    simp only [EncoderGetInputBufferSize.spec, calleeEntry_def] at h
    obtain ⟨rfl, hγ⟩ := h
    subst γ'
    wp_call
    case pre => simp [EncoderGetLookaheadSize.spec]
    case post =>
    intro v γ' h
    simp only [EncoderGetLookaheadSize.spec, calleeEntry_def] at h
    obtain ⟨rfl, hγ⟩ := h
    subst γ'
    refine WpD.lassign_seq (v := (encOf γ hse).matchScanIndex) (by
      wp_eval [h1f, hlm]; simp only [memory] at fit; omega) ?_
    wp_call
    case pre => simpa [EncoderIsFinishing.spec, calleeEntry_def, updLocal_glob] using blk
    case post =>
    intro v γ' h
    simp only [EncoderIsFinishing.spec, calleeEntry_def, updLocal_glob] at h
    obtain ⟨rfl, hγ⟩ := h
    subst γ'
    generalize hF : BV.binaryTotal 8 BvBinOp.and (encOf γ hse).flags Encoder.FLAG_IS_FINISHING = F
    refine ex_if_assign (bv := decide (F ≠ 0)) (v := if F ≠ 0 then 1 else 16) ?hb ?h1 ?h2 ?_
    case hb => wp_eval
    case h1 =>
      intro h
      simp only [decide_eq_true_eq] at h
      wp_eval [h]
    case h2 =>
      intro h
      simp only [decide_eq_false_iff_not, Decidable.not_not] at h
      wp_eval [h]
    have hlim : 1 ≤ (if F ≠ 0 then (1 : Int) else 16) := by split <;> omega
    have hagree0 : AgreeBelow (memory γ) (putEncMem (memory γ) hse (encOf γ hse)) (γ.vars "heap_top") := by
      rw [putEncMem_encOf blk]; exact ⟨rfl, fun _ _ => rfl⟩
    wp_if hE
    · rw [h0f] at hE
      have hE2 := hE.2
      clear hE
      refine WpD.seq_wp ?_
      wp_if hF2
      · refine WpD.retv (v := 8) rfl ?_
        simp only [onOk_ret, returning_post_ret_some]
        refine ⟨none, memory γ, trivial, ?_, (withMemory_self γ).symm, ?_⟩
        · simp only [EncoderModel.stStepSearch, hF, ne_eq, hF2, not_false_eq_true, ↓reduceIte,
            Encoder.FLUSH_BITS] at hE2 ⊢
          simp only [hE2, ↓reduceIte]
        · simp only [EncoderModel.stStepSearch, hF, ne_eq, hE2, if_true]
          exact hagree0
      · refine WpD.retv (v := 7) rfl ?_
        simp only [onOk_ret, returning_post_ret_some]
        refine ⟨none, memory γ, trivial, ?_, (withMemory_self γ).symm, ?_⟩
        · subst hF2
          simp only [EncoderModel.stStepSearch, hF, ne_eq, not_true_eq_false, ↓reduceIte,
            Encoder.SAVE_BACKLOG] at hE2 ⊢
          simp only [hE2, ↓reduceIte]
        · simp only [EncoderModel.stStepSearch, hF, ne_eq, hE2, if_true]
          exact hagree0
    · refine WpD.skip_seq ?_
      rw [h0f] at hE
      have hE2 := hE.2
      clear hE
      have hms : (encOf γ hse).matchScanIndex < (encOf γ hse).inputSize := by
        revert hE2 hlim; split <;> intros <;> omega
      wp_call
      case pre => simp [EncoderGetInputOffset.spec]
      case post =>
      intro v γ' h
      simp only [EncoderGetInputOffset.spec, calleeEntry_def] at h
      obtain ⟨rfl, hγ⟩ := h
      subst γ'
      refine WpD.lassign_seq (v := 256 + (encOf γ hse).matchScanIndex) (by wp_eval; omega) ?_
      refine WpD.lassign_seq (v := (encOf γ hse).matchScanIndex) (by wp_eval; omega) ?_
      refine WpD.lassign_seq (v := 16) (by wp_eval) ?_
      have hsml : 1 ≤ EncoderModel.searchMaxLength (encOf γ hse) ∧
          EncoderModel.searchMaxLength (encOf γ hse) ≤ 16 ∧
          EncoderModel.searchMaxLength (encOf γ hse) ≤ (encOf γ hse).inputSize - (encOf γ hse).matchScanIndex := by
        unfold EncoderModel.searchMaxLength; split <;> (try simp only [bvN_def, Int.reducePow]) <;> omega
      refine ex_when_assign (bv := decide ((encOf γ hse).inputSize - (encOf γ hse).matchScanIndex < 16))
        (v := EncoderModel.searchMaxLength (encOf γ hse)) ?hb ?h1 ?h2 ?_
      case hb =>
        wp_eval [h0f]
        simp only [memory] at fit; constructor <;> omega
      case h1 =>
        intro h
        simp only [decide_eq_true_eq] at h
        wp_eval [h0f]
        refine ⟨by simp only [memory] at fit; constructor <;> omega, ?_⟩
        unfold EncoderModel.searchMaxLength; rw [if_pos h, bvN_def]; rfl
      case h2 =>
        intro h
        simp only [decide_eq_false_iff_not] at h
        wp_eval
        unfold EncoderModel.searchMaxLength; rw [if_neg h]
      refine WpD.lassign_seq (v := γ.vars "heap_top") (by wp_eval) ?_
      wp_call
      case pre => simp [ArenaAlloc.spec]
      case post =>
      intro v γ' h
      simp only [ArenaAlloc.spec, calleeEntry_def, updLocal_glob] at h
      rw [if_neg (by omega)] at h
      obtain ⟨rfl, rfl⟩ := h
      wp_if hneg
      · exfalso; omega
      refine WpD.skip_seq ?_
      have htl : (γ.vars "heap_top").toNat < (memory γ).length := by omega
      refine store_seq_g (i := γ.vars "heap_top") (v := 0)
        (g' := withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
          ((memory γ).set (γ.vars "heap_top").toNat 0)) ?hi ?hv htop0 ?hb (glob_put (withMemory_self _).symm) ?_
      case hi => wp_eval
      case hv => wp_eval
      case hb => exact htl
      have blk2 : EncoderBlock (withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
          ((memory γ).set (γ.vars "heap_top").toNat 0)) hse :=
        ex_encBlock_withMemory (γ := Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1)) blk
          (by simp only [List.length_set]; rfl)
      have henc2 := ex_encOf_set_above (γ := γ) (γ' := Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
        (hse := hse) (i := (γ.vars "heap_top").toNat) (v := 0) (by omega) (by omega)
      wp_call
      case pre =>
        simp only [EncoderFindLongestMatch.spec, calleeEntry_def, updLocal_glob]
        rw [henc2]
        refine ⟨⟨blk2, by rw [henc2]; exact wf'⟩, hsound, by omega, by omega, by omega, hsml.1, hsml.2.1, by omega,
          ⟨htop0, by omega, by simp only [memory_withMemory, List.length_set]; omega⟩, ?_⟩
        unfold Disjoint; rw [encSize]; omega
      case post =>
      intro r γ3 h
      simp only [EncoderFindLongestMatch.spec, calleeEntry_def, updLocal_glob] at h
      rw [henc2] at h
      have hnot : ¬ ((encOf γ hse).inputSize - (if F ≠ 0 then (1:Int) else 16) < (encOf γ hse).matchScanIndex) := by
        simp only [ne_eq]; omega
      have hnone : EncoderModel.stStepSearch (encOf γ hse) none =
          (3, { encOf γ hse with matchScanIndex := ((encOf γ hse).matchScanIndex + 1) % 65536, matchLength := 0 }) := by
        simp only [EncoderModel.stStepSearch, hF, hnot, ↓reduceIte, Encoder.YIELD_TAG_BIT, bvT_add, Int.reducePow]
      have hsome : ∀ r len : Int, EncoderModel.stStepSearch (encOf γ hse) (some (r, len)) =
          (3, { encOf γ hse with matchPos := r, matchLength := len }) := by
        intro r len
        simp only [EncoderModel.stStepSearch, hF, hnot, ↓reduceIte, Encoder.YIELD_TAG_BIT]
      have hgG := (putEnc_encOf blk2).symm
      rw [henc2] at hgG
      rcases h with ⟨rfl, rfl⟩ | ⟨len, hl2, hlm', hr1, hr256, hmatch, rfl⟩
      · wp_if hm
        · obtain ⟨-, -, -, h1x, -⟩ := enc_fields hgG blk2 hl
          refine ex_sfs 1 (((encOf γ hse).matchScanIndex + 1) % 65536) hgG blk2 hl (by decide)
            (by wp_eval <;> rfl) ?_ (enc_set_1 _ _) ?_
          · wp_eval [h1x]
            refine ⟨by omega, ?_⟩
            rw [mem_of_glob rfl, List.length_set]; omega
          refine ex_sfs 2 0 rfl blk2 hl (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_2 _ _) ?_
          refine WpD.gassign_seq (v := γ.vars "heap_top") (by wp_eval) ?_
          refine WpD.retv (v := 3) rfl ?_
          simp only [returning_post_ret_some]
          have hfin := ex_ss_final (w := 0) (e' := { { encOf γ hse with matchScanIndex := ((encOf γ hse).matchScanIndex + 1) % 65536 } with matchLength := 0 }) blk hl hbt htl
          refine ⟨none, _, trivial, by rw [hnone], hfin.1, ?_⟩
          rw [hnone]; exact hfin.2
        · exact absurd rfl hm
      · have hG' : setCell (withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
            ((memory γ).set (γ.vars "heap_top").toNat 0)) (γ.vars "heap_top") len =
            withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
              ((memory γ).set (γ.vars "heap_top").toNat len) := by
          simp only [setCell, memory_withMemory, withMemory_withMemory, List.set_set]
        rw [hG']
        have blk3 : EncoderBlock (withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
            ((memory γ).set (γ.vars "heap_top").toNat len)) hse :=
          ex_encBlock_withMemory (γ := Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1)) blk
            (by simp only [List.length_set]; rfl)
        have henc3 := ex_encOf_set_above (γ := γ) (γ' := Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
          (hse := hse) (i := (γ.vars "heap_top").toNat) (v := len) (by omega) (by omega)
        have hg3 := (putEnc_encOf blk3).symm
        rw [henc3] at hg3
        wp_if hm
        · exfalso; omega
        · refine ex_sfs 3 r hg3 blk3 hl (by decide) (by wp_eval <;> rfl) (by wp_eval) (enc_set_3 _ _) ?_
          have hrd := enc_rd_out (rfl (a := putEnc (withMemory (Globals.setVar γ "heap_top" (γ.vars "heap_top" + 1))
              ((memory γ).set (γ.vars "heap_top").toNat len)) hse { encOf γ hse with matchPos := r }))
            blk3 hl (a := (γ.vars "heap_top").toNat) (.inr (by omega))
          rw [memory_withMemory, List.getElem?_set_self (by omega)] at hrd
          refine ex_sfs 2 len rfl blk3 hl (by decide) (by wp_eval <;> rfl) ?_ (enc_set_2 _ _) ?_
          · wp_eval [hrd]
            refine ⟨⟨htop0, ?_⟩, rfl⟩
            rw [enc_len (e := { encOf γ hse with matchPos := r }) rfl blk3 hl, memory_withMemory, List.length_set]; omega
          refine WpD.gassign_seq (v := γ.vars "heap_top") (by wp_eval) ?_
          refine WpD.retv (v := 3) rfl ?_
          simp only [returning_post_ret_some]
          have hfin := ex_ss_final (w := len) (e' := { { encOf γ hse with matchPos := r } with matchLength := len }) blk hl hbt htl
          have hsend : EncoderModel.searchEnd (encOf γ hse) = 256 + (encOf γ hse).matchScanIndex := by
            unfold EncoderModel.searchEnd; rw [bvT_add]; simp only [Int.reducePow]; omega
          refine ⟨some (r, len), _, ⟨hr1, hr256, hl2, hlm', fun i hi => ?_⟩, by rw [hsome], hfin.1, ?_⟩
          · rw [hsend]; exact hmatch i hi
          · rw [hsome]; exact hfin.2
    · simp only [memory] at fit; constructor <;> omega
  · exact hpre.elim

end HS

theorem heatshrink_encoder_st_step_search_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderStStepSearch.contract Heatshrink.Specs.library.table "encoder_st_step_search" :=
  HS.encoderStStepSearch_wp
