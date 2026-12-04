set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem encoderAddTagBit_wp : ProcWp CT EncoderAddTagBit.contract PT "encoder_add_tag_bit" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderAddTagBit.contract, VoidSpec.toContract, EncoderAddTagBit.spec, void_pre] at hpre ⊢
  split at hpre
  · rename_i hse buf bufSize os tag
    simp only [encoder_add_tag_bit, encoder_add_tag_bitBody]
    wp_call
    case pre => simp only [EncoderPushBits.spec, calleeEntry_def]; exact ⟨hpre, by decide, by decide⟩
    case post =>
      intro γ' h
      simp only [EncoderPushBits.spec] at h
      simp only [void_post_ok]; exact h
  · exact hpre.elim

end HS

theorem heatshrink_encoder_add_tag_bit_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderAddTagBit.contract Heatshrink.Specs.library.table "encoder_add_tag_bit" :=
  HS.encoderAddTagBit_wp
