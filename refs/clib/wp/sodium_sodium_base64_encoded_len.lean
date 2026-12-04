/-! Reference proof for `sodium_sodium_base64_encoded_len` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem encodedLenMacro_eq
    {binLen variant : Int} (valid : ValidVariant variant) (fits : FitsSize binLen)
    (bound : binLen / 3 ≤ (SIZE_MAX - 5) / 4) :
    encodedLenMacro binLen variant = (b64Length variant binLen.toNat : Int) + 1 := by
  obtain ⟨lo, hi⟩ := fits
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le lo
  have hN : N < 2 ^ 64 := by omega
  have hq : N / 3 ≤ (2 ^ 64 - 6) / 4 := by
    simp only [SIZE_MAX] at bound; omega
  have hdiv : BitVec.ofNat 64 N / 3 = BitVec.ofNat 64 (N / 3) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt hN]
    omega
  have hdiv' : BitVec.ofNat 64 N / 3#64 = BitVec.ofNat 64 (N / 3) := hdiv
  have hrem : BitVec.ofNat 64 N - BitVec.ofNat 64 (N / 3) * 3 = BitVec.ofNat 64 (N % 3) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_mul]
    omega
  have hcond : ¬ (BitVec.allOnes 64 - 5) / 4 < BitVec.ofNat 64 (N / 3) := by
    rw [BitVec.lt_def]; simp; omega
  have hr : N % 3 < 3 := Nat.mod_lt _ (by decide)
  simp only [encodedLenMacro, BitVec.ofInt_natCast, BitVec.natCast_eq_ofNat, hdiv, hdiv',
    hrem, hcond, ite_false, Int.toNat_natCast]
  have key : ∀ k : BitVec 64, k.toNat ≤ 4 →
      ((BitVec.ofNat 64 (N / 3) * 4#64 + k + 1).toNat = 4 * (N / 3) + k.toNat + 1) := by
    intro k hk
    simp [BitVec.toNat_add, BitVec.toNat_mul]
    omega
  simp only [ValidVariant, VARIANT_ORIGINAL, VARIANT_ORIGINAL_NO_PADDING, VARIANT_URLSAFE,
    VARIANT_URLSAFE_NO_PADDING] at valid
  have hNq : N = 3 * (N / 3) + N % 3 := by omega
  rcases valid with rfl | rfl | rfl | rfl <;>
  · generalize N % 3 = r at hr hNq
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    · rw [key _ (by decide)]
      simp [b64Length, sextetCount, padLength, padded, VARIANT_ORIGINAL, VARIANT_URLSAFE]
      omega

theorem encodedLen : ProcWp Γ EncodedLen.contract P.table "sodium_base64_encoded_len" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [n, v], ⟨hv, ⟨hn0, hn1⟩, hb⟩ =>
  simp only [sodium_base64_encoded_len, sodium_base64_encoded_lenBody, EncodedLen.contract,
    ReturnSpec.toContract, EncodedLen.spec]
  wp_call
  case pre => exact hv
  case post =>
  rintro γ' rfl
  wp_vc
  rw [encodedLenMacro_eq hv ⟨hn0, hn1⟩ hb]
  have hm : n % 18446744073709551616 = n := Int.emod_eq_of_lt hn0 (by omega)
  have hb' : n / 3 ≤ 4611686018427387902 := by simp only [SIZE_MAX] at hb; omega
  have h3 : n / 3 * 3 % 18446744073709551616 = n / 3 * 3 := Int.emod_eq_of_lt (by omega) (by omega)
  have hr : (n - n / 3 * 3) % 18446744073709551616 = n - n / 3 * 3 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp only [hm, h3, Int.emod_emod_of_dvd, hr]
  refine ⟨by omega, fun _ => ⟨fun h => by omega, fun _ => ?_⟩⟩
  have hn : n = (n.toNat : Int) := (Int.toNat_of_nonneg hn0).symm
  generalize n.toNat = N at hn
  subst hn
  simp only [ValidVariant, VARIANT_ORIGINAL, VARIANT_ORIGINAL_NO_PADDING, VARIANT_URLSAFE,
    VARIANT_URLSAFE_NO_PADDING] at hv
  have hr3 : (N : Int) - N / 3 * 3 = ((N % 3 : Nat) : Int) := by omega
  rw [hr3]
  have hNr : N % 3 < 3 := Nat.mod_lt _ (by decide)
  have hNq : N = 3 * (N / 3) + N % 3 := by omega
  generalize N % 3 = r at hNr hNq
  rcases hv with rfl | rfl | rfl | rfl <;>
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    · simp [b64Length, sextetCount, padLength, padded, VARIANT_ORIGINAL, VARIANT_URLSAFE]
      omega

end SodiumRef

theorem sodium_sodium_base64_encoded_len_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.EncodedLen.contract Sodium.Specs.library.table "sodium_base64_encoded_len" :=
  SodiumRef.encodedLen
