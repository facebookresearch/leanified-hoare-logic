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

theorem bvR_ult (w : Nat) (a b : Int) :
    BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) := Lib.bvCmp_ult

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

theorem ex_oa {γ : GlobalState} {hse buf bufSize os : Int}
    (h : OutputArea γ hse Encoder.size buf bufSize os) :
    0 ≤ buf ∧ 0 ≤ bufSize ∧ buf.toNat + bufSize.toNat ≤ (memory γ).length ∧ 0 ≤ os ∧
      os.toNat + 1 ≤ (memory γ).length ∧ bufSize < 18446744073709551616 ∧
      (hse + 1035 ≤ buf ∨ buf + bufSize ≤ hse) ∧ (hse + 1035 ≤ os ∨ os + 1 ≤ hse) ∧
      (buf + bufSize ≤ os ∨ os + 1 ≤ buf) := by
  obtain ⟨⟨a, b, c⟩, ⟨d, -, f⟩, ⟨-, g⟩, hd⟩ := h
  simp only [PairwiseDisjoint, Disjoint, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, encSize, Int.toNat_one] at hd f
  omega

/-- `can_take_byte`'s answer as a strict bound, the counter below 2^64. -/
theorem ex_ult_iff {c b : Int} (hc0 : 0 ≤ c) (hcb : c ≤ b) (hb : b < 18446744073709551616) :
    BV.relation 64 .ult c b = true ↔ c < b := by
  rw [bvR_ult, decide_eq_true_eq, Int.emod_eq_of_lt hc0 (by simp; omega),
    Int.emod_eq_of_lt (by omega) (by simp; omega)]

theorem ex_pob_zero {e e' : Enc} {sent : Int} {p : List Int}
    (h : EncoderModel.pushOutgoingBits e = (sent, e', p)) (hs : ¬ 0 < sent) : e' = e ∧ p = [] := by
  unfold EncoderModel.pushOutgoingBits at h
  dsimp only at h
  split at h
  · split at h
    · exfalso; simp only [Prod.mk.injEq] at h; omega
    · exfalso; omega
  · split at h
    · exfalso; simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; exact ⟨h.2.1.symm, h.2.2.symm⟩

theorem encoderStYieldBrLength_wp :
    ProcWp CT EncoderStYieldBrLength.contract PT "encoder_st_yield_br_length" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderStYieldBrLength.contract, ReturnSpec.toContract, EncoderStYieldBrLength.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hse buf bufSize os
    obtain ⟨⟨blk, wf⟩, hoa, hc0, hcle⟩ := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    obtain ⟨-, -, -, ho0, hofit, hbs, -, -, -⟩ := ex_oa hoa
    have bA : (hse + 1).toNat < (memory γ).length := by omega
    have bB : (hse + 2).toNat < (memory γ).length := by omega
    obtain ⟨hlm, -, -, hf1, hf2, -⟩ := enc_fields hg0 blk hl
    clear hl0 fit
    simp only [memory] at bA bB
    simp only [encoder_st_yield_br_length, encoder_st_yield_br_lengthBody]
    wp_call
    case pre =>
      simp only [EncoderCanTakeByte.spec, calleeEntry_def]
      exact ⟨ho0, by omega, by simpa using hofit⟩
    case post =>
      intro v γ' h
      simp only [EncoderCanTakeByte.spec, updLocal_glob, calleeEntry_def] at h
      obtain ⟨rfl, hγ⟩ := h
      subst γ'
      by_cases hult : BV.relation 64 .ult (cell γ os) bufSize = true
      · have hlt : cell γ os < bufSize := (ex_ult_iff hc0 hcle hbs).1 hult
        rw [if_pos hult]
        wp_if hok
        wp_call
        case pre =>
          simp only [EncoderPushOutgoingBits.spec, calleeEntry_def]
          exact ⟨⟨blk, wf⟩, hoa, hc0, hlt⟩
        case post =>
          intro v γ' h
          simp only [EncoderPushOutgoingBits.spec, updLocal_glob, calleeEntry_def] at h
          generalize hPO : EncoderModel.pushOutgoingBits (encOf γ hse) = PO at h
          obtain ⟨sent, e1, ps⟩ := PO
          obtain ⟨rfl, hγ'⟩ := h
          subst γ'
          wp_if hp
          · have hp' : 0 < v := by omega
            refine WpD.retv (v := 6) rfl ?_
            simp only [returning_post_ret_some, EncoderModel.stYieldBrLength, hult, ↓reduceIte, hPO, hp']
            first | trivial | exact ⟨trivial, trivial⟩ | exact ⟨trivial, rfl⟩
          · have hp' : ¬ 0 < v := by omega
            obtain ⟨rfl, rfl⟩ := ex_pob_zero hPO hp'
            have hγ : withMemory γ (encoderOutputMemory γ hse (encOf γ hse) buf os []) = γ := by
              show withMemory γ (putEncMem (memory γ) hse (encOf γ hse)) = γ
              rw [putEncMem_encOf blk, withMemory_self]
            dsimp only
            rw [hγ]
            refine store_seq_g (i := hse + 1) (v := BV.binaryTotal 16 .add (encOf γ hse).matchScanIndex (encOf γ hse).matchLength)
              (by wp_eval) (by wp_eval [hf1, hf2, hlm, bvT_add]; omega) (by omega) (by rw [hlm]; exact bA)
              (enc_st (e' := { encOf γ hse with matchScanIndex := (BV.binaryTotal 16 .add (encOf γ hse).matchScanIndex (encOf γ hse).matchLength) })
                hg0 blk hl 1 (by decide) (by simp) (enc_set_1 _ _)) ?_
            have hl2 : ({ encOf γ hse with matchScanIndex := (BV.binaryTotal 16 .add (encOf γ hse).matchScanIndex (encOf γ hse).matchLength) }).index.length = 512 ∧
                ({ encOf γ hse with matchScanIndex := (BV.binaryTotal 16 .add (encOf γ hse).matchScanIndex (encOf γ hse).matchLength) }).buffer.length = 512 := hl
            generalize he2 : { encOf γ hse with matchScanIndex := (BV.binaryTotal 16 .add (encOf γ hse).matchScanIndex (encOf γ hse).matchLength) } = e2 at hl2 ⊢
            refine store_seq_g (i := hse + 2) (v := 0) (g' := putEnc γ hse { e2 with matchLength := 0 })
              ?hi ?hv (by omega) ?hb ?hg ?_
            case hg => exact enc_st rfl blk hl2 2 (by decide) (by simp) (enc_set_2 _ _)
            case hi => wp_eval
            case hv => wp_eval
            case hb =>
              show _ < ((putEnc _ hse _).arrs "mem").length
              rw [enc_len rfl blk hl2]; exact bB
            refine WpD.retv (v := 2) rfl ?_
            simp only [returning_post_ret_some, EncoderModel.stYieldBrLength, hult, ↓reduceIte, hPO, hp']
            refine ⟨by trivial, ?_⟩
            subst he2
            rfl
      · rw [if_neg hult]
        wp_if hok
        refine WpD.retv (v := 6) rfl ?_
        simp only [returning_post_ret_some, EncoderModel.stYieldBrLength, hult]
        refine ⟨by trivial, ?_⟩
        show γ = withMemory γ (putEncMem (memory γ) hse (encOf γ hse))
        rw [putEncMem_encOf blk, withMemory_self]
  · exact hpre.elim

end HS

theorem heatshrink_encoder_st_yield_br_length_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderStYieldBrLength.contract Heatshrink.Specs.library.table "encoder_st_yield_br_length" :=
  HS.encoderStYieldBrLength_wp
