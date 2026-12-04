/-! Reference proof for `sodium_arena_reset` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem arenaReset : ProcWp Γ ArenaReset.contract P.table "arena_reset" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [f], ⟨h1, h2⟩ =>
  simp only at h2
  simp only [Memory.arena_reset, Memory.arena_resetBody, ArenaReset.contract,
    VoidSpec.toContract, ArenaReset.spec]
  wp_vc
  exact ⟨by omega, fun _ => rfl⟩

end SodiumRef

theorem sodium_arena_reset_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.ArenaReset.contract Sodium.Specs.library.table "arena_reset" :=
  SodiumRef.arenaReset
