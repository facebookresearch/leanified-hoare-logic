/-! Reference proof for `sodium_b64_byte_to_urlsafe_char` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem byteToUrlsafeChar :
    ProcWp Γ ByteToUrlsafeChar.contract P.table "b64_byte_to_urlsafe_char" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [x], ⟨h0, h1⟩ =>
  refine WpD.retv (v := b64Char true x) ?_ ⟨rfl, rfl⟩
  simp only [b64_byte_to_urlsafe_char, b64_byte_to_urlsafe_charBody]
  wp_eval
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < 64 := by omega
  clear h0 h1 hlen hpre
  revert n
  decide

end SodiumRef

theorem sodium_b64_byte_to_urlsafe_char_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.ByteToUrlsafeChar.contract Sodium.Specs.library.table "b64_byte_to_urlsafe_char" :=
  SodiumRef.byteToUrlsafeChar
