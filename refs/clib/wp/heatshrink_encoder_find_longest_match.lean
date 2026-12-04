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

theorem withMemory_self (state : Globals) : withMemory state (memory state) = state := by
  simp only [withMemory, Globals.putArr, memory]
  congr 1; funext a; simp only [upd]; split <;> simp_all

theorem getD_writeBlock_inside {contents cells : List Int} {base : Int} {offset : Nat}
    (fits : base.toNat + cells.length ≤ contents.length) (inside : offset < cells.length) :
    (writeBlock contents base cells)[base.toNat + offset]?.getD 0 = cells[offset]?.getD 0 := by
  have prefixLength : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  simp only [writeBlock, List.append_assoc]
  rw [List.getElem?_append_right (by omega), prefixLength, Nat.add_sub_cancel_left,
    List.getElem?_append_left inside]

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

theorem enc_rd {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    (k : Nat) (hk : k < 1035) :
    (g.arrs "mem")[(hse + k).toNat]?.getD 0 = e.cells[k]?.getD 0 := by
  have fit := blk.2.2.2; rw [encSize] at fit
  rw [mem_of_glob hg, putEncMem, show (hse + k).toNat = hse.toNat + k by have := blk.2.1; omega]
  exact getD_writeBlock_inside (by rw [enc_cells_length, hl.1, hl.2]; simpa using fit)
    (by rw [enc_cells_length, hl.1, hl.2]; omega)

theorem enc_cell_index (e : Enc) (j : Nat) (hj : j < e.index.length) :
    e.cells[11 + j]?.getD 0 = e.index[j]?.getD 0 := by
  simp only [Enc.cells, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
  simp

theorem enc_cell_buffer (e : Enc) (hi : e.index.length = 512) (j : Nat) :
    e.cells[523 + j]?.getD 0 = e.buffer[j]?.getD 0 := by
  simp only [Enc.cells, List.append_assoc]
  rw [List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega),
    List.getElem?_append_right (by simp only [List.length_cons, List.length_nil, hi]; omega)]
  simp only [List.length_cons, List.length_nil, hi]
  rw [show 523 + j - (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) - 512 = j by omega]

theorem enc_rd_index {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    {j : Int} (hj0 : 0 ≤ j) (hj : j < 512) :
    (g.arrs "mem")[(hse + 11 + j).toNat]?.getD 0 = e.index[j.toNat]?.getD 0 := by
  have := enc_rd hg blk hl (11 + j.toNat) (by omega)
  rw [show hse + ((11 + j.toNat : Nat) : Int) = hse + 11 + j by omega,
    enc_cell_index e j.toNat (by omega)] at this
  exact this

theorem enc_rd_buffer {g γ : GlobalState} {hse : Int} {e : Enc} (hg : g = putEnc γ hse e)
    (blk : EncoderBlock γ hse) (hl : e.index.length = 512 ∧ e.buffer.length = 512)
    {j : Int} (hj0 : 0 ≤ j) (hj : j < 512) :
    (g.arrs "mem")[(hse + 523 + j).toNat]?.getD 0 = e.buffer[j.toNat]?.getD 0 := by
  have := enc_rd hg blk hl (523 + j.toNat) (by omega)
  rw [show hse + ((523 + j.toNat : Nat) : Int) = hse + 523 + j by omega,
    enc_cell_buffer e hl.1 j.toNat] at this
  exact this

/-- The chain walk's invariant over the scalars it updates. -/
def exFlmInv (buf : List Int) (start end_ maxlen go mm mi pos : Int) : Prop :=
  (go = 0 ∨ (go = 1 ∧ mm < maxlen)) ∧ 0 ≤ mm ∧
  (mm = 0 ∨ (1 ≤ mm ∧ mm ≤ maxlen ∧ start ≤ mi ∧ mi < end_ ∧
     ∀ i : Nat, (i : Int) < mm → buf[(mi + i).toNat]?.getD 0 % 256 = buf[(end_ + i).toNat]?.getD 0 % 256)) ∧
  (pos = 65535 ∨ (0 ≤ pos ∧ pos < end_ ∧ buf[pos.toNat]?.getD 0 = buf[end_.toNat]?.getD 0))

/-- The next position of the chain, from `IndexSound`. -/
theorem ex_chain_next {e : Enc} (hs : IndexSound e) (hin : e.inputSize ≤ 256) {p : Int} (hp0 : 0 ≤ p) (hp : p < 256 + e.inputSize)
    {end_ : Int} (hpe : p ≤ end_)
    (hpb : e.buffer[p.toNat]?.getD 0 = e.buffer[end_.toNat]?.getD 0) :
    e.index[p.toNat]?.getD 0 % 65536 = e.index[p.toNat]?.getD 0 ∧
    (e.index[p.toNat]?.getD 0 = 65535 ∨ (0 ≤ e.index[p.toNat]?.getD 0 ∧ e.index[p.toNat]?.getD 0 < end_ ∧
      e.buffer[(e.index[p.toNat]?.getD 0).toNat]?.getD 0 = e.buffer[end_.toNat]?.getD 0)) := by
  have h := hs p.toNat (by omega)
  simp only [List.getD_eq_getElem?_getD] at h
  rcases h with h | ⟨h0, h1, h2⟩
  · rw [h]; exact ⟨rfl, .inl rfl⟩
  · refine ⟨by omega, .inr ⟨h0, by omega, ?_⟩⟩
    rw [h2, hpb]

theorem ex_sle16 {s p : Int} (hs0 : 0 ≤ s) (hs : s < 256) (hp0 : 0 ≤ p) (hp : p < 65536) :
    (s.bmod (2 ^ 16) ≤ p.bmod (2 ^ 16)) ↔ (p < 32768 ∧ s ≤ p) := by
  simp only [Int.bmod, Int.reducePow]
  rw [Int.emod_eq_of_lt hs0 (by omega), Int.emod_eq_of_lt hp0 (by omega)]
  split <;> split <;> omega

theorem encoderFindLongestMatch_wp :
    ProcWp CT EncoderFindLongestMatch.contract PT "encoder_find_longest_match" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderFindLongestMatch.contract, ReturnSpec.toContract, EncoderFindLongestMatch.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hse start end_ maxlen ml
    obtain ⟨⟨blk, wf⟩, hsound, he0, he1, hst, hm1, hm16, hem, hrv, hdis⟩ := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    obtain ⟨-, -, hbs, hin0, hin, -⟩ := wf
    clear hl0
    simp only [encoder_find_longest_match, encoder_find_longest_matchBody]
    refine WpD.lassign_seq (v := hse + 523) (by wp_eval) ?_
    refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
    refine WpD.lassign_seq (v := 65535) (by wp_eval) ?_
    refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
    refine WpD.lassign_seq (v := hse + 523 + end_) (by wp_eval) ?_
    obtain ⟨hn16, hn⟩ := ex_chain_next hsound hin (p := end_) (by omega) he1 (Int.le_refl _) rfl
    refine WpD.lassign_seq (v := (encOf γ hse).index[end_.toNat]?.getD 0) (by
      wp_eval
      rw [enc_rd_index hg0 blk hl (by omega) (by omega), hn16]
      exact ⟨⟨by omega, by simp only [memory] at fit; omega⟩, rfl⟩) ?_
    refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
    wp_while_framed (fun τ => τ.glob = γ ∧ exFlmInv (encOf γ hse).buffer start end_ maxlen
      (τ.loc "go") (τ.loc "match_maxlen") (τ.loc "match_index") (τ.loc "pos"))
    case init =>
      wp_eval
      exact ⟨.inr ⟨rfl, by omega⟩, Int.le_refl 0, .inl rfl, hn⟩
    case guard =>
      intro τ _ _
      by_cases h : τ.loc "go" = 1
      · exact ⟨_, by simp only [evalBExpr, evalExpr, h]; rfl⟩
      · exact ⟨false, by wp_eval [h]⟩
    case body =>
      intro τ ⟨hgl, hgo, hmm0, hmm, hpos⟩ hA hb
      have lhse : τ.loc "hse" = hse := by have := hA.loc "hse" rfl; wp_eval at this; exact this
      have lstart : τ.loc "start" = start := by have := hA.loc "start" rfl; wp_eval at this; exact this
      have lend : τ.loc "end" = end_ := by have := hA.loc "end" rfl; wp_eval at this; exact this
      have lmax : τ.loc "maxlen" = maxlen := by have := hA.loc "maxlen" rfl; wp_eval at this; exact this
      have lbuf : τ.loc "buf" = hse + 523 := by have := hA.loc "buf" rfl; wp_eval at this; exact this
      have lneedle : τ.loc "needlepoint" = hse + 523 + end_ := by
        have := hA.loc "needlepoint" rfl; wp_eval at this; exact this
      clear hA
      wp_eval [lstart] at hb
      obtain ⟨hgo1, hsle⟩ := hb
      have hpc : 0 ≤ τ.loc "pos" ∧ τ.loc "pos" < end_ ∧
          (encOf γ hse).buffer[(τ.loc "pos").toNat]?.getD 0 = (encOf γ hse).buffer[end_.toNat]?.getD 0 := by
        rcases hpos with h | h
        · rw [h] at hsle; simp only [Int.bmod, Int.reducePow] at hsle
          rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsle; split at hsle <;> omega
        · exact h
      obtain ⟨hp0, hpe, hpb⟩ := hpc
      have hsp : start ≤ τ.loc "pos" := ((ex_sle16 (by omega) (by omega) hp0 (by omega)).1 hsle).2
      have hmmax : τ.loc "match_maxlen" < maxlen := by rcases hgo with h | h <;> omega
      clear hsle hpos hgo
      have rbuf : ∀ j : Int, 0 ≤ j → j < 512 → ∀ x : Int, x = hse + 523 + j →
          (τ.glob.arrs "mem")[x.toNat]?.getD 0 = (encOf γ hse).buffer[j.toNat]?.getD 0 := by
        intro j hj0 hj x hx; subst hx; rw [hgl]; exact enc_rd_buffer hg0 blk hl hj0 hj
      have ridx : ∀ j : Int, 0 ≤ j → j < 512 → ∀ x : Int, x = hse + 11 + j →
          (τ.glob.arrs "mem")[x.toNat]?.getD 0 = (encOf γ hse).index[j.toNat]?.getD 0 := by
        intro j hj0 hj x hx; subst hx; rw [hgl]; exact enc_rd_index hg0 blk hl hj0 hj
      have hlenm : (τ.glob.arrs "mem").length = (memory γ).length := by rw [hgl]; rfl
      have rbufG : ∀ j : Int, 0 ≤ j → j < 512 → ∀ x : Int, x = hse + 523 + j →
          (γ.arrs "mem")[x.toNat]?.getD 0 = (encOf γ hse).buffer[j.toNat]?.getD 0 := by
        intro j hj0 hj x hx; subst hx; exact enc_rd_buffer hg0 blk hl hj0 hj
      refine WpD.lassign_seq (v := hse + 523 + τ.loc "pos") (by wp_eval [lbuf]) ?_
      refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
      have hpm0 : 0 ≤ τ.loc "pos" + τ.loc "match_maxlen" := by omega
      have hpm1 : τ.loc "pos" + τ.loc "match_maxlen" < 512 := by omega
      have hem0 : 0 ≤ end_ + τ.loc "match_maxlen" := by omega
      have hem1 : end_ + τ.loc "match_maxlen" < 512 := by omega
      obtain ⟨hn16', hn'⟩ := ex_chain_next hsound hin hp0 (by omega) (Int.le_of_lt hpe) hpb
      have hnextG : ∀ σ : State, σ.glob = γ → σ.loc "hse" = hse → σ.loc "pos" = τ.loc "pos" →
          evalExpr (BV.cast 16 (A "mem" (V "hse" + 11 + V "pos"))) σ =
            .ok ((encOf γ hse).index[(τ.loc "pos").toNat]?.getD 0) := by
        intro σ hσg hσh hσp
        wp_eval [hσh, hσp]
        rw [hσg, enc_rd_index hg0 blk hl hp0 (by omega), hn16']
        exact ⟨⟨by omega, by show _ < (memory γ).length; omega⟩, rfl⟩
      have hnext := hnextG τ hgl lhse rfl
      wp_if hc
      · refine WpD.lassign (v := (encOf γ hse).index[(τ.loc "pos").toNat]?.getD 0) hnext ?_
        refine ⟨by wp_eval [hgl], ?_⟩
        wp_eval
        exact ⟨.inr ⟨hgo1, hmmax⟩, hmm0, hmm, hn'⟩
      · clear hc
        refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
        refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
        wp_while_framed (fun τ' => τ'.glob = γ ∧ (τ'.loc "go2" = 0 ∨ τ'.loc "go2" = 1) ∧
          1 ≤ τ'.loc "len" ∧ τ'.loc "len" ≤ maxlen ∧
          ∀ k : Nat, (k : Int) < τ'.loc "len" →
            (encOf γ hse).buffer[(τ.loc "pos" + k).toNat]?.getD 0 % 256 =
              (encOf γ hse).buffer[(end_ + k).toNat]?.getD 0 % 256)
        case init =>
          wp_eval
          refine ⟨hgl, by omega, fun k hk => ?_⟩
          have : k = 0 := by omega
          subst this
          simp only [Int.ofNat_zero, Int.add_zero, hpb]
        case guard =>
          intro τ' _ _
          by_cases h : τ'.loc "go2" = 1
          · exact ⟨_, by simp only [evalBExpr, evalExpr, h]; rfl⟩
          · exact ⟨false, by wp_eval [h]⟩
        case body =>
          intro τ' ⟨hgl', hgo2, hl1, hlm, hmatch⟩ hA' hb'
          have lmax' : τ'.loc "maxlen" = maxlen := by
            have := hA'.loc "maxlen" rfl; wp_eval [lmax] at this; exact this
          have lneedle' : τ'.loc "needlepoint" = hse + 523 + end_ := by
            have := hA'.loc "needlepoint" rfl; wp_eval [lneedle] at this; exact this
          have lpp : τ'.loc "pospoint" = hse + 523 + τ.loc "pos" := by
            have := hA'.loc "pospoint" rfl; wp_eval at this; exact this
          clear hA'
          wp_eval [lmax'] at hb'
          obtain ⟨hg21, hlt⟩ := hb'
          have hlenm' : (τ'.glob.arrs "mem").length = (memory γ).length := by rw [hgl']; rfl
          wp_if hc2
          · refine WpD.lassign (v := 0) (by wp_eval) ?_
            refine ⟨hgl', ?_⟩
            wp_eval
            exact ⟨hl1, hlm, hmatch⟩
          · rw [lneedle', lpp, hgl', rbufG (τ.loc "pos" + τ'.loc "len") (by omega) (by omega) _ (by omega),
              rbufG (end_ + τ'.loc "len") (by omega) (by omega) _ (by omega)] at hc2
            refine WpD.lassign (v := τ'.loc "len" + 1) (by wp_eval; omega) ?_
            refine ⟨hgl', ?_⟩
            wp_eval
            refine ⟨.inr hg21, by omega, by omega, fun k hk => ?_⟩
            by_cases hk' : (k : Int) < τ'.loc "len"
            · exact hmatch k hk'
            · have hkl : (k : Int) = τ'.loc "len" := by omega
              rw [hkl]; exact hc2.2.2
          · rw [lneedle', lpp, hlenm']
            refine ⟨by omega, by omega, by omega, by omega⟩
        case exit =>
          intro τ' ⟨hgl', hgo2, hl1, hlm, hmatch⟩ hA' hb'
          have lhse' : τ'.loc "hse" = hse := by
            have := hA'.loc "hse" rfl; wp_eval [lhse] at this; exact this
          have lmax' : τ'.loc "maxlen" = maxlen := by
            have := hA'.loc "maxlen" rfl; wp_eval [lmax] at this; exact this
          have lpos' : τ'.loc "pos" = τ.loc "pos" := by
            have := hA'.loc "pos" rfl; wp_eval at this; exact this
          have lmm' : τ'.loc "match_maxlen" = τ.loc "match_maxlen" := by
            have := hA'.loc "match_maxlen" rfl; wp_eval at this; exact this
          have lmi' : τ'.loc "match_index" = τ.loc "match_index" := by
            have := hA'.loc "match_index" rfl; wp_eval at this; exact this
          have lgo' : τ'.loc "go" = 1 := by
            have := hA'.loc "go" rfl; wp_eval [hgo1] at this; exact this
          clear hA' hb'
          wp_if hc3
          · wp_eval [lmm'] at hc3
            refine WpD.lassign_seq (v := τ'.loc "len") (by wp_eval) ?_
            refine WpD.lassign_seq (v := τ.loc "pos") (by wp_eval [lpos']; omega) ?_
            wp_if hc4
            · wp_eval [lmax'] at hc4
              refine WpD.lassign (v := 0) (by wp_eval) ?_
              refine ⟨hgl', ?_⟩
              wp_eval [lpos']
              exact ⟨.inl rfl, by omega, .inr ⟨hl1, hlm, hsp, hpe, hmatch⟩, .inr ⟨hp0, hpe, hpb⟩⟩
            · wp_eval [lmax'] at hc4
              refine WpD.lassign (v := (encOf γ hse).index[(τ.loc "pos").toNat]?.getD 0)
                (hnextG _ hgl' (by wp_eval [lhse']) (by wp_eval [lpos'])) ?_
              refine ⟨hgl', ?_⟩
              wp_eval [lgo']
              exact ⟨.inr ⟨rfl, by omega⟩, by omega, .inr ⟨hl1, hlm, hsp, hpe, hmatch⟩, hn'⟩
          · wp_eval [lmm'] at hc3
            refine WpD.lassign (v := (encOf γ hse).index[(τ.loc "pos").toNat]?.getD 0)
              (hnextG _ hgl' (by wp_eval [lhse']) (by wp_eval [lpos'])) ?_
            refine ⟨hgl', ?_⟩
            wp_eval [lgo', lmm', lmi']
            exact ⟨.inr ⟨rfl, hmmax⟩, hmm0, hmm, hn'⟩
      · rw [lneedle, hlenm]
        refine ⟨by omega, by omega, by omega, by omega⟩
    case exit =>
      intro τ ⟨hgl, hgo, hmm0, hmm, hpos⟩ hA hb
      have lend : τ.loc "end" = end_ := by have := hA.loc "end" rfl; wp_eval at this; exact this
      have lml : τ.loc "match_length" = ml := by
        have := hA.loc "match_length" rfl; wp_eval at this; exact this
      clear hA hb
      refine WpD.lassign_seq (v := 13) (by wp_eval) ?_
      wp_if hw
      · try wp_eval at hw
        rcases hmm with h0 | ⟨hm1', hmx, hsm, hme, hmatch⟩
        · exfalso; omega
        obtain ⟨hrv0, -, hrvfit⟩ := hrv
        refine WpD.seq_wp ?_
        refine store_seq_g (i := ml) (v := τ.loc "match_maxlen")
          (g' := setCell γ ml (τ.loc "match_maxlen")) ?hi ?hv hrv0
          (by rw [updLocal_glob, hgl]; exact (show ml.toNat < (memory γ).length by omega)) ?hg ?_
        case hi => wp_eval [lml]
        case hv => wp_eval
        case hg =>
          rw [show setCell γ ml (τ.loc "match_maxlen") =
            withMemory γ ((τ.glob.arrs "mem").set ml.toNat (τ.loc "match_maxlen")) by rw [hgl]; rfl]
          exact glob_put ((updLocal_glob ..).trans (hgl.trans (withMemory_self γ).symm))
        refine WpD.retv (v := end_ - τ.loc "match_index") (by wp_eval [lend]; omega) ?_
        simp only [onOk_ret, returning_post_ret_some]
        refine .inr ⟨τ.loc "match_maxlen", by omega, hmx, by omega, by omega, fun i hi => ?_, rfl⟩
        have := hmatch i hi
        rw [show end_ - (end_ - τ.loc "match_index") + (i : Int) = τ.loc "match_index" + i by omega]
        simp only [bvN_def, List.getD_eq_getElem?_getD, Int.reducePow]
        exact this
      · refine WpD.skip_seq ?_
        refine WpD.retv (v := 65535) rfl ?_
        exact .inl ⟨rfl, hgl⟩
  · exact hpre.elim

end HS

theorem heatshrink_encoder_find_longest_match_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderFindLongestMatch.contract Heatshrink.Specs.library.table "encoder_find_longest_match" :=
  HS.encoderFindLongestMatch_wp
