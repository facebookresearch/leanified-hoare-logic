open LHL.WP LHL.Bench.Clib.Lwip LHL.Bench.Clib.Lwip.TCB
  LHL.Bench.Clib.Lwip.IntermediateSpecs

abbrev TL : ProcTable := Lwip.Specs.library.table

abbrev GL : Contracts := specContracts TL Lwip.Specs.contractTable

theorem arenaReset_wp : ProcWp GL ArenaReset.contract TL "arena_reset" := by
  refine ⟨Memory.arena_reset, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hlen with
  | [c], _ =>
  simp only [ArenaReset.contract, ArenaReset.spec, VoidSpec.toContract, Contract.void] at hpre ⊢
  simp only [Memory.arena_reset, Memory.arena_resetBody]
  wp_vc
  exact ⟨fun h => by omega, fun _ => rfl⟩

theorem lwip_arena_reset_ok :
    LHL.WP.ProcWp (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable) Lwip.IntermediateSpecs.ArenaReset.contract Lwip.Specs.library.table "arena_reset" :=
  arenaReset_wp
