set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem bvR_ult (w : Nat) (a b : Int) :
    BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) := Lib.bvCmp_ult

theorem withMemory_self (state : Globals) : withMemory state (memory state) = state := by
  simp only [withMemory, Globals.putArr, memory]
  congr 1; funext a; simp only [upd]; split <;> simp_all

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

theorem encSize : Encoder.size = 1035 := by decide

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

theorem encoderStYieldLiteral_wp :
    ProcWp CT EncoderStYieldLiteral.contract PT "encoder_st_yield_literal" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderStYieldLiteral.contract, ReturnSpec.toContract, EncoderStYieldLiteral.spec, returning_pre] at hpre ⊢
  split at hpre
  · rename_i hse buf bufSize os
    obtain ⟨⟨blk, wf⟩, hoa, hc0, hcle⟩ := hpre
    have hl0 := encOf_lengths blk
    have hl : (encOf γ hse).index.length = 512 ∧ (encOf γ hse).buffer.length = 512 := ⟨hl0.1, hl0.2.1⟩
    have hg0 := (putEnc_encOf blk).symm
    have fit := blk.2.2.2; rw [encSize] at fit
    have h1 := blk.1
    obtain ⟨-, -, -, ho0, hofit, hbs, -, -, -⟩ := ex_oa hoa
    clear hl0 fit
    simp only [encoder_st_yield_literal, encoder_st_yield_literalBody]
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
          simp only [EncoderPushLiteralByte.spec, calleeEntry_def]
          exact ⟨⟨blk, wf⟩, hoa, hc0, hlt⟩
        case post =>
          intro γ' h
          simp only [EncoderPushLiteralByte.spec, updLocal_glob, calleeEntry_def] at h
          refine WpD.retv (v := 2) rfl ?_
          simp only [returning_post_ret_some, EncoderModel.stYieldLiteral, hult, ↓reduceIte]
          exact ⟨by trivial, h⟩
      · rw [if_neg hult]
        wp_if hok
        refine WpD.retv (v := 4) rfl ?_
        simp only [returning_post_ret_some, EncoderModel.stYieldLiteral, hult]
        refine ⟨by trivial, ?_⟩
        show γ = withMemory γ (putEncMem (memory γ) hse (encOf γ hse))
        rw [putEncMem_encOf blk, withMemory_self]
  · exact hpre.elim

end HS

theorem heatshrink_encoder_st_yield_literal_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderStYieldLiteral.contract Heatshrink.Specs.library.table "encoder_st_yield_literal" :=
  HS.encoderStYieldLiteral_wp
