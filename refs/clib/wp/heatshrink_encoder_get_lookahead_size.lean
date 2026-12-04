set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem encoderGetLookaheadSize_wp :
    ProcWp CT EncoderGetLookaheadSize.contract PT "encoder_get_lookahead_size" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderGetLookaheadSize.contract, ReturnSpec.toContract,
    EncoderGetLookaheadSize.spec, returning_pre] at hpre ⊢
  split at hpre
  · simp only [encoder_get_lookahead_size, encoder_get_lookahead_sizeBody]
    wp_vc
    done
  · exact hpre.elim

end HS

theorem heatshrink_encoder_get_lookahead_size_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderGetLookaheadSize.contract Heatshrink.Specs.library.table "encoder_get_lookahead_size" :=
  HS.encoderGetLookaheadSize_wp
