/-! Reference proof for `sodium_sodium_base64_check_variant` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem checkVariant : ProcWp Γ CheckVariant.contract P.table "sodium_base64_check_variant" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [v], hv =>
  have hv : ValidVariant v := hv
  simp only [ValidVariant, VARIANT_ORIGINAL, VARIANT_ORIGINAL_NO_PADDING, VARIANT_URLSAFE,
    VARIANT_URLSAFE_NO_PADDING] at hv
  simp only [sodium_base64_check_variant, sodium_base64_check_variantBody, CheckVariant.contract,
    VoidSpec.toContract, CheckVariant.spec]
  rcases hv with rfl | rfl | rfl | rfl <;> wp_vc <;> decide

end SodiumRef

theorem sodium_sodium_base64_check_variant_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.CheckVariant.contract Sodium.Specs.library.table "sodium_base64_check_variant" :=
  SodiumRef.checkVariant
