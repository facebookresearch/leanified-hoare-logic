open LHL.WP LHL.Bench.Clib.Lwip LHL.Bench.Clib.Lwip.TCB
  LHL.Bench.Clib.Lwip.IntermediateSpecs

abbrev TL : ProcTable := Lwip.Specs.library.table

abbrev GL : Contracts := specContracts TL Lwip.Specs.contractTable

theorem and_byte (m k : Nat) : m &&& ((2 ^ 8 - 1) * 2 ^ k) = m / 2 ^ k % 2 ^ 8 * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : k ≤ i
  · simp [h, Bool.and_comm]
  · simp [h]

theorem or_aligned (k a b : Nat) (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  rw [Nat.mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb]

set_option maxRecDepth 100000 in
theorem htonl_mod32 (c : Int) : htonl c = htonl (c % 4294967296) := by
  unfold htonl; omega

theorem htonl_digits (a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    htonl (((a + b * 256 + c * 65536 + d * 16777216 : Nat) : Int)) =
      ((d + c * 256 + b * 65536 + a * 16777216 : Nat) : Int) := by
  unfold htonl; omega

theorem nat_digits (m : Nat) (h : m < 4294967296) :
    m = m % 256 + m / 256 % 256 * 256 + m / 65536 % 256 * 65536 + m / 16777216 % 256 * 16777216 := by
  omega

theorem htonl_or (a b c d : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    ((a * 16777216 ||| b * 65536) % 4294967296 ||| c * 256) % 4294967296 ||| d =
      d + c * 256 + b * 65536 + a * 16777216 := by
  rw [or_aligned 24 (a * 16777216) _ (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]
  rw [Nat.mod_eq_of_lt (by omega : a * 16777216 + b * 65536 < 4294967296)]
  rw [or_aligned 16 (a * 16777216 + b * 65536) _ (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]
  rw [Nat.mod_eq_of_lt (by omega : a * 16777216 + b * 65536 + c * 256 < 4294967296)]
  rw [or_aligned 8 (a * 16777216 + b * 65536 + c * 256) _ (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]
  omega

theorem L1 (m : Nat) : m % 256 * 16777216 % 4294967296 = m % 256 * 16777216 := by omega

theorem L2 (m : Nat) : m / 256 % 256 * 256 * 256 % 4294967296 = m / 256 % 256 * 65536 := by omega

theorem L3 (m : Nat) : m / 65536 % 256 * 65536 % 4294967296 / 256 = m / 65536 % 256 * 256 := by omega

theorem L4 (m : Nat) : m / 16777216 % 256 * 16777216 % 4294967296 / 16777216 = m / 16777216 % 256 := by omega

theorem htonl_eval (σ : State) : evalExpr (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "n") 255) 24) (BV.shl 32 (BV.band 32 (V "n") 65280) 8)) (BV.lshr 32 (BV.band 32 (V "n") 16711680) 8)) (BV.lshr 32 (BV.band 32 (V "n") 4278190080) 24)) σ = .ok (htonl (σ.loc "n")) := by
  wp_eval
  generalize σ.loc "n" = c
  rw [htonl_mod32]
  have hc : c % 4294967296 = (((c % 4294967296).toNat : Nat) : Int) :=
    (Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))).symm
  have hlt : (c % 4294967296).toNat < 4294967296 := by omega
  rw [hc]
  generalize (c % 4294967296).toNat = m at hlt ⊢
  have e : ∀ x : Nat, ((x : Int) * 16777216 % 4294967296 % 4294967296).toNat = x * 16777216 % 4294967296 := by
    intro x; omega
  have e2 : ∀ x : Nat, ((x : Int) * 256 % 4294967296 % 4294967296).toNat = x * 256 % 4294967296 := by
    intro x; omega
  have e3 : ∀ x : Nat, ((x : Int) % 4294967296).toNat = x % 4294967296 := by
    intro x; omega
  have e4 : ∀ x : Nat, ((x : Int) % 4294967296 / 256 % 4294967296).toNat = x % 4294967296 / 256 := by
    intro x; omega
  have e5 : ∀ x : Nat, ((x : Int) % 4294967296 / 16777216 % 4294967296).toNat = x % 4294967296 / 16777216 := by
    intro x; omega
  simp only [e, e2, e3, e4, e5, Int.toNat_natCast]
  rw [show (255 : Nat) = (2 ^ 8 - 1) * 2 ^ 0 from rfl,
    show (65280 : Nat) = (2 ^ 8 - 1) * 2 ^ 8 from rfl,
    show (16711680 : Nat) = (2 ^ 8 - 1) * 2 ^ 16 from rfl,
    show (4278190080 : Nat) = (2 ^ 8 - 1) * 2 ^ 24 from rfl]
  rw [and_byte m 0, and_byte m 8, and_byte m 16, and_byte m 24]
  simp only [Nat.reducePow, Nat.mul_one, Nat.div_one]
  rw [L1, L2, L3, L4, htonl_or _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  conv => rhs; rw [nat_digits m hlt]
  rw [htonl_digits _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]

theorem htonl_wp : ProcWp GL Htonl.contract TL "lwip_htonl" := by
  refine ⟨lwip_htonl, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen -
  match vs, hlen with
  | [c], _ =>
  simp only [Htonl.contract, Htonl.spec, ReturnSpec.toContract, Contract.returning]
  simp only [lwip_htonl, lwip_htonlBody]
  exact .retv (htonl_eval _) ⟨by simp [calleeEntry, assignParams, upd], rfl⟩

theorem lwip_lwip_htonl_ok :
    LHL.WP.ProcWp (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable) Lwip.IntermediateSpecs.Htonl.contract Lwip.Specs.library.table "lwip_htonl" :=
  htonl_wp
