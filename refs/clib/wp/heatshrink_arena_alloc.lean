set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem arenaAlloc_wp : ProcWp CT ArenaAlloc.contract PT "arena_alloc" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [ArenaAlloc.contract, ReturnSpec.toContract, ArenaAlloc.spec, returning_pre] at hpre ⊢
  split at hpre
  · rename_i n
    simp only [Memory.arena_alloc, Memory.arena_allocBody]
    wp_vc
    refine ⟨fun h => by simp [h], fun h => ⟨fun h2 => by simp [h2], fun h2 => ?_⟩⟩
    rw [if_neg (by omega)]; rfl
  · exact hpre.elim

end HS

theorem heatshrink_arena_alloc_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.ArenaAlloc.contract Heatshrink.Specs.library.table "arena_alloc" :=
  HS.arenaAlloc_wp
