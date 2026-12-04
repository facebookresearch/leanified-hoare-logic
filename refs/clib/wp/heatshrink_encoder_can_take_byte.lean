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

theorem encoderCanTakeByte_wp :
    ProcWp CT EncoderCanTakeByte.contract PT "encoder_can_take_byte" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderCanTakeByte.contract, ReturnSpec.toContract,
    EncoderCanTakeByte.spec, returning_pre] at hpre ⊢
  split at hpre
  · rename_i buf bufSize outputSize
    obtain ⟨ho0, -, hofit⟩ := hpre
    simp only [encoder_can_take_byte, encoder_can_take_byteBody]
    wp_vc
    simp only [memory, cell, Int.toNat_one, bvR_ult, List.getD_eq_getElem?_getD,
      decide_eq_true_eq] at *
    refine ⟨⟨ho0, by omega⟩, fun h => ?_, fun h => ?_⟩ <;> split <;> omega
  · exact hpre.elim

end HS

theorem heatshrink_encoder_can_take_byte_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderCanTakeByte.contract Heatshrink.Specs.library.table "encoder_can_take_byte" :=
  HS.encoderCanTakeByte_wp
