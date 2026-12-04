set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem encoderStSaveBacklog_wp :
    ProcWp CT EncoderStSaveBacklog.contract PT "encoder_st_save_backlog" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [EncoderStSaveBacklog.contract, ReturnSpec.toContract, EncoderStSaveBacklog.spec,
    returning_pre] at hpre ⊢
  split at hpre
  · rename_i hse
    simp only [encoder_st_save_backlog, encoder_st_save_backlogBody]
    wp_call
    case pre => simp only [EncoderSaveBacklog.spec, calleeEntry_def]; exact hpre
    case post =>
      intro γ' h
      simp only [EncoderSaveBacklog.spec, calleeEntry_def] at h
      refine WpD.retv (v := 0) rfl ?_
      exact ⟨rfl, h⟩
  · exact hpre.elim

end HS

theorem heatshrink_encoder_st_save_backlog_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.EncoderStSaveBacklog.contract Heatshrink.Specs.library.table "encoder_st_save_backlog" :=
  HS.encoderStSaveBacklog_wp
