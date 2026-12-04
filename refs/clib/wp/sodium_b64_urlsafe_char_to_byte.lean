/-! Reference proof for `sodium_b64_urlsafe_char_to_byte` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem urlsafeCharToByte :
    ProcWp Γ UrlsafeCharToByte.contract P.table "b64_urlsafe_char_to_byte" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [c], _ =>
  simp only [b64_urlsafe_char_to_byte, b64_urlsafe_char_to_byteBody, UrlsafeCharToByte.contract,
    ReturnSpec.toContract, UrlsafeCharToByte.spec]
  wp_vc [BV.norm]
  have h0 : 0 ≤ c % 256 := Int.emod_nonneg _ (by decide)
  have h1 : c % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  generalize c % 256 = m at h0 h1 ⊢
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < 256 := by omega
  clear h0 h1 hlen hpre
  revert n
  decide +kernel

end SodiumRef

theorem sodium_b64_urlsafe_char_to_byte_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.UrlsafeCharToByte.contract Sodium.Specs.library.table "b64_urlsafe_char_to_byte" :=
  SodiumRef.urlsafeCharToByte
