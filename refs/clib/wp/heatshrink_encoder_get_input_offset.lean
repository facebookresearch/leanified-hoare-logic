set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem encoderGetInputOffset_wp :
    ProcWp CT EncoderGetInputOffset.contract PT "encoder_get_input_offset" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderGetInputOffset.contract, ReturnSpec.toContract,
    EncoderGetInputOffset.spec, returning_pre] at hpre ⊢
  split at hpre
  · simp only [encoder_get_input_offset, encoder_get_input_offsetBody]
    wp_call
    case pre => simp [EncoderGetInputBufferSize.spec]
    case post =>
      intro v γ' h
      simp only [EncoderGetInputBufferSize.spec] at h
      obtain ⟨rfl, rfl⟩ := h
      wp_vc
  · exact hpre.elim

end HS

theorem heatshrink_encoder_get_input_offset_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderGetInputOffset.contract Heatshrink.Specs.library.table "encoder_get_input_offset" :=
  HS.encoderGetInputOffset_wp
