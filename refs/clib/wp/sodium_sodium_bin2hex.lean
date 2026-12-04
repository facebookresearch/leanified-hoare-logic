/-! Reference proof for `sodium_sodium_bin2hex` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

/-- Close a goal about one byte `b` (`0 ≤ b < 256` by `omega`) by
    checking the 256 values in the kernel. -/
theorem byte_forall {P : Int → Prop} (h : ∀ n : Nat, n < 256 → P n) :
    ∀ b : Int, 0 ≤ b → b < 256 → P b := by
  intro b h0 h1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact h n (by omega)

syntax "byte_dec " term : tactic
macro_rules
  | `(tactic| byte_dec $b) => `(tactic| (
      have h0 : 0 ≤ $b := by omega
      have h1 : $b < 256 := by omega
      revert h0 h1
      generalize $b = bb
      revert bb
      refine byte_forall ?_
      decide +kernel))

theorem getD_region {state : Globals} {base length : Int} {offset : Nat}
    (valid : RegionValid state base length) (inside : (offset : Int) < length) :
    (region state base length).getD offset 0 = cell state (base + offset) := by
  obtain ⟨hb, hl, hfit⟩ := valid
  unfold region cell
  have hoff : offset < length.toNat := by omega
  have hidx : (base + offset).toNat = base.toNat + offset := by omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hoff, List.getElem?_drop]

theorem getD_writeBlock_outside {contents cells : List Int} {base : Int} {address : Nat}
    (fits : base.toNat + cells.length ≤ contents.length)
    (outside : address < base.toNat ∨ base.toNat + cells.length ≤ address) :
    (writeBlock contents base cells).getD address 0 = contents.getD address 0 := by
  unfold writeBlock
  simp only [List.getD_eq_getElem?_getD]
  rcases outside with h | h
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    simp only [List.length_append, List.length_take]
    congr 2
    omega

theorem region_length {state : Globals} {base length : Int}
    (valid : RegionValid state base length) :
    (region state base length).length = length.toNat := by
  obtain ⟨_, _, hfit⟩ := valid
  simp only [region, List.length_take, List.length_drop]
  omega

theorem memory_withMemory (state : Globals) (c : List Int) : memory (withMemory state c) = c := by
  simp [memory, withMemory, Globals.putArr, upd]

theorem withMemory_self (state : Globals) : withMemory state (memory state) = state := by
  simp only [withMemory, Globals.putArr, memory, Lib.upd_eta]

theorem writeBlock_length {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem writeBlock_snoc {contents cells : List Int} {base value : Int}
    (inside : base.toNat + cells.length < contents.length) :
    (writeBlock contents base cells).set (base.toNat + cells.length) value =
      writeBlock contents base (cells ++ [value]) := by
  have prefixLength : (contents.take base.toNat ++ cells).length = base.toNat + cells.length := by
    simp only [List.length_append, List.length_take]; omega
  unfold writeBlock
  have split : contents.drop (base.toNat + cells.length) =
      contents[base.toNat + cells.length] :: contents.drop (base.toNat + cells.length + 1) :=
    List.drop_eq_getElem_cons inside
  rw [List.set_append_right _ _ (by omega), prefixLength, Nat.sub_self, split,
    List.set_cons_zero, List.length_append, List.length_singleton, ← Nat.add_assoc]
  simp

theorem writeBlock_nil (contents : List Int) (base : Int) (h : base.toNat ≤ contents.length) :
    writeBlock contents base [] = contents := by
  simp [writeBlock, List.take_append_drop]

theorem byteString_getD {bytes : List Int} (valid : ByteString bytes) (n : Nat) :
    0 ≤ bytes.getD n 0 ∧ bytes.getD n 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bytes[n]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    exact valid v (List.mem_of_getElem? h)

theorem hexEncode_length (bytes : List Int) : (hexEncode bytes).length = 2 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b t ih => simp [hexEncode, ih]; omega

theorem hexEncode_append (a b : List Int) : hexEncode (a ++ b) = hexEncode a ++ hexEncode b := by
  induction a with
  | nil => rfl
  | cons x t ih => simp [hexEncode, ih]

theorem take_succ_getD {l : List Int} {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k 0] := by
  rw [List.getD_eq_getElem?_getD]; exact Lib.take_succ_getD h

theorem hex_step {mem0 x : List Int} {hex : Int} {k : Nat} (hk : k < x.length) (h0 : 0 ≤ hex)
    (fits : hex.toNat + 2 * x.length ≤ mem0.length) :
    ((writeBlock mem0 hex (hexEncode (x.take k))).set (hex + 2 * k).toNat
        (hexChar (x.getD k 0 / 16))).set (hex + (2 * k + 1)).toNat (hexChar (x.getD k 0 % 16)) =
      writeBlock mem0 hex (hexEncode (x.take (k + 1))) := by
  have hl : (hexEncode (x.take k)).length = 2 * k := by
    rw [hexEncode_length, List.length_take]; omega
  have e1 : (hex + 2 * k).toNat = hex.toNat + (hexEncode (x.take k)).length := by omega
  rw [e1, writeBlock_snoc (by omega)]
  have e2 : (hex + (2 * k + 1)).toNat = hex.toNat + (hexEncode (x.take k) ++ [hexChar (x.getD k 0 / 16)]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [e2, writeBlock_snoc (by simp only [List.length_append, List.length_singleton]; omega),
    take_succ_getD hk, hexEncode_append]
  simp [hexEncode]

theorem bin2hex_ok : ProcWp Γ Bin2hex.contract P.table "sodium_bin2hex" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [hex, hexMax, bin, n], ⟨hn0, hn1, hcap, ⟨hm0, hm1⟩, hbin, hhex, hdis, hbytes⟩ =>
  simp only [sodium_bin2hex, sodium_bin2hexBody, Bin2hex.contract, ReturnSpec.toContract,
    Bin2hex.spec]
  have hn1' : n < 9223372036854775807 := by simp only [SIZE_MAX] at hn1; omega
  clear hn1
  wp_step
  refine WpD.ite_false_seq ?_ ?_
  · wp_eval
    simp (disch := omega) only [Int.emod_eq_of_lt]
    omega
  simp only [RegionValid, Disjoint] at hbin hhex hdis
  wp_step
  wp_while (fun τ => τ.loc "hex" = hex ∧ τ.loc "bin" = bin ∧ τ.loc "bin_len" = n ∧
    ∃ k : Nat, τ.loc "i" = k ∧ k ≤ n ∧
      τ.glob = withMemory γ (writeBlock (memory γ) hex (hexEncode ((region γ bin n).take k))))
  case init =>
    refine ⟨rfl, rfl, rfl, 0, rfl, by omega, ?_⟩
    simp only [List.take_zero, hexEncode]
    rw [writeBlock_nil _ _ (by omega)]
    exact (withMemory_self γ).symm
  case guard =>
    rintro τ ⟨hh, hb, hn, k, hk, hkn, hg⟩
    exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨hh, hb, hn, k, hk, hkn, hg⟩ hguard
    wp_eval [hk, hn] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hx := region_length (state := γ) (base := bin) (length := n) ⟨hbin.1, hn0, hbin.2.2⟩
    have hβ := byteString_getD hbytes k
    simp only at hβ
    have hlenW : (writeBlock (memory γ) hex (hexEncode (List.take k (region γ bin n)))).length =
        (memory γ).length := by
      apply writeBlock_length
      rw [hexEncode_length, List.length_take]; omega
    have hmemτ : τ.glob.arrs "mem" =
        writeBlock (memory γ) hex (hexEncode (List.take k (region γ bin n))) := by
      rw [hg]; exact memory_withMemory _ _
    have hread : (τ.glob.arrs "mem")[(bin + k).toNat]?.getD 0 = (region γ bin n).getD k 0 := by
      rw [hmemτ, ← List.getD_eq_getElem?_getD, getD_writeBlock_outside, getD_region ⟨hbin.1, hn0, hbin.2.2⟩ (by omega)]
      · rfl
      · rw [hexEncode_length, List.length_take]; omega
      · rw [hexEncode_length, List.length_take]; omega
    have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by rw [hmemτ, hlenW]
    generalize hβdef : (region γ bin n).getD k 0 = β at hβ hread
    refine WpD.lassign_seq (v := β % 16) ?_ ?_
    · wp_eval_omega [hb, hk, hlenτ]
      rw [hread]; byte_dec β
    refine WpD.lassign_seq (v := β / 16) ?_ ?_
    · wp_eval_omega [hb, hk, hlenτ]
      rw [hread]; byte_dec β
    refine WpD.lassign_seq (v := hexChar (β % 16) * 256 + hexChar (β / 16)) ?_ ?_
    · wp_eval
      byte_dec β
    refine WpD.store_seq (i := hex + 2 * k) (v := hexChar (β / 16)) ?_ ?_ (by omega) ?_ ?_
    · wp_eval [hh, hk]
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    · wp_eval
      byte_dec β
    · wp_eval [hlenτ]; omega
    refine WpD.lassign_seq (v := hexChar (β % 16)) ?_ ?_
    · wp_eval
      byte_dec β
    refine WpD.store_seq (i := hex + (2 * k + 1)) (v := hexChar (β % 16)) ?_ ?_ (by omega) ?_ ?_
    · wp_eval [hh, hk]
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    · wp_eval
      byte_dec β
    · wp_eval [hlenτ]; omega
    refine WpD.lassign (v := k + 1) ?_ ?_
    · wp_eval [hk]
      simp (disch := omega) only [Int.emod_eq_of_lt]
    wp_eval
    refine ⟨hh, hb, hn, k + 1, by push_cast; rfl, by omega, ?_⟩
    rw [hmemτ, ← hβdef, hex_step (by omega) hhex.1 (by omega)]
    rw [hg]
    simp only [withMemory, Globals.putArr, Lib.upd_upd_same]
  case exit =>
    rintro τ ⟨hh, hb, hn, k, hk, hkn, hg⟩ hguard
    wp_eval [hk, hn] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hkn' : (k : Int) = n := by omega
    have hx := region_length (state := γ) (base := bin) (length := n) ⟨hbin.1, hn0, hbin.2.2⟩
    have htake : (region γ bin n).take k = region γ bin n := by
      apply List.take_of_length_le; omega
    rw [htake] at hg
    have hlenW : (writeBlock (memory γ) hex (hexEncode (region γ bin n))).length =
        (memory γ).length := by
      apply writeBlock_length
      rw [hexEncode_length]; omega
    have hmemτ : τ.glob.arrs "mem" = writeBlock (memory γ) hex (hexEncode (region γ bin n)) := by
      rw [hg]; exact memory_withMemory _ _
    have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by rw [hmemτ, hlenW]
    refine WpD.store_seq (i := hex + 2 * n) (v := 0) ?_ ?_ (by omega) ?_ ?_
    · wp_eval [hh, hk]
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    · rfl
    · wp_eval [hlenτ]; omega
    refine WpD.retv (v := hex) (by wp_eval [hh]) ?_
    wp_eval
    have e1 : (hex + 2 * n).toNat = hex.toNat + (hexEncode (region γ bin n)).length := by
      rw [hexEncode_length]; omega
    rw [hmemτ, e1, writeBlock_snoc (by rw [hexEncode_length]; omega), hg]
    simp only [withMemory, Globals.putArr, Lib.upd_upd_same]

end SodiumRef

theorem sodium_sodium_bin2hex_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.Bin2hex.contract Sodium.Specs.library.table "sodium_bin2hex" :=
  SodiumRef.bin2hex_ok
