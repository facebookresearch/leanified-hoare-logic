/-! Reference proof for `sodium_arena_alloc` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem arenaAlloc : ProcWp Γ ArenaAlloc.contract P.table "arena_alloc" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [n], _ =>
  simp only [Memory.arena_alloc, Memory.arena_allocBody, ArenaAlloc.contract,
    ReturnSpec.toContract, ArenaAlloc.spec]
  wp_vc
  refine ⟨fun h => by simp [h], fun h => ⟨fun h' => by simp [h'], fun h' => ?_⟩⟩
  split
  · omega
  · rfl

end SodiumRef

theorem sodium_arena_alloc_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.ArenaAlloc.contract Sodium.Specs.library.table "arena_alloc" :=
  SodiumRef.arenaAlloc
