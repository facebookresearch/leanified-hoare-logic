open LHL.WP LHL.Bench.Clib.Lwip LHL.Bench.Clib.Lwip.TCB
  LHL.Bench.Clib.Lwip.IntermediateSpecs

abbrev TL : ProcTable := Lwip.Specs.library.table

abbrev GL : Contracts := specContracts TL Lwip.Specs.contractTable

theorem arenaAlloc_wp : ProcWp GL ArenaAlloc.contract TL "arena_alloc" := by
  refine ⟨Memory.arena_alloc, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hlen with
  | [c], _ =>
  simp only [Memory.arena_alloc, Memory.arena_allocBody]
  wp_vc
  simp only [ArenaAlloc.contract, ArenaAlloc.spec, ReturnSpec.toContract, Contract.returning,
    State.updGVar, State.updLocal, Globals.setVar]
  refine ⟨fun h => by simp [h], fun h0 => ⟨fun h => by simp [h], fun h => ?_⟩⟩
  simp [show ¬ (c < 0 ∨ γ.vars "mem_cap" < γ.vars "heap_top" + c) by omega]

theorem lwip_arena_alloc_ok :
    LHL.WP.ProcWp (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable) Lwip.IntermediateSpecs.ArenaAlloc.contract Lwip.Specs.library.table "arena_alloc" :=
  arenaAlloc_wp
