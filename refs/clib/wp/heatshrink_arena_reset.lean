set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem arenaReset_wp : ProcWp CT ArenaReset.contract PT "arena_reset" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [ArenaReset.contract, VoidSpec.toContract, ArenaReset.spec, void_pre] at hpre ⊢
  split at hpre
  · rename_i ff
    simp only [Memory.arena_reset, Memory.arena_resetBody]
    wp_vc
    exact ⟨by omega, fun _ => rfl⟩
  · exact hpre.elim

end HS

theorem heatshrink_arena_reset_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.ArenaReset.contract Heatshrink.Specs.library.table "arena_reset" :=
  HS.arenaReset_wp
