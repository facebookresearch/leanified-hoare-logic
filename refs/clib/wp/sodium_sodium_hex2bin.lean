/-! Reference proof for `sodium_sodium_hex2bin` (extracted from the `sodiumMain` reference). -/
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

theorem take_succ_getD {l : List Int} {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k 0] := by
  rw [List.getD_eq_getElem?_getD]; exact Lib.take_succ_getD h

theorem hexDecode_spec_aux :
    ∀ (text bytes : List Int), hexDecode text = some bytes →
    text.length = 2 * bytes.length ∧
      ∀ j, j < bytes.length → ∃ high low,
        hexValue (text.getD (2 * j) 0) = some high ∧
          hexValue (text.getD (2 * j + 1) 0) = some low ∧ bytes.getD j 0 = 16 * high + low
  | [], bytes, decodes => by
    simp [hexDecode] at decodes
    subst decodes
    simp
  | [_], _, decodes => by simp [hexDecode] at decodes
  | high :: low :: rest, bytes, decodes => by
    simp only [hexDecode] at decodes
    split at decodes
    · rename_i h l bs hh hl hr
      simp only [Option.some.injEq] at decodes
      subst decodes
      obtain ⟨hlen, hj⟩ := hexDecode_spec_aux rest bs hr
      refine ⟨by simp [hlen]; omega, ?_⟩
      intro j hjlt
      cases j with
      | zero => exact ⟨h, l, by simpa using hh, by simpa using hl, by simp⟩
      | succ k =>
        have hk : k < bs.length := by simpa using hjlt
        obtain ⟨a, b, ha, hb, hv⟩ := hj k hk
        refine ⟨a, b, ?_, ?_, ?_⟩
        · have : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
          rw [this]; simpa using ha
        · have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
          rw [this]; simpa using hb
        · simpa using hv
    · simp at decodes

theorem hexValue_range {c value : Int} (digit : hexValue c = some value) :
    0 ≤ c ∧ c < 256 ∧ 0 ≤ value ∧ value < 16 := by
  unfold hexValue at digit
  split at digit
  · cases digit; omega
  · split at digit
    · cases digit; omega
    · split at digit
      · cases digit; omega
      · cases digit

theorem or_nibble : ∀ a < 16, ∀ b < 16, (16 * a ||| b) = 16 * a + b := by decide

theorem hex2bin_ok : ProcWp Γ Hex2bin.contract P.table "sodium_hex2bin" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [bin, binMax, hex, hexLen, ignore, lenPtr, hexEnd],
    ⟨hig, hhe, hlp, ⟨hbm0, hbm1⟩, ⟨hhl0, hhl1⟩, hhex, hlpv, bytes, hdec, hbl, hbinv, hdis⟩ =>
  simp only at hig hhe hlp hhex hlpv hdec hbinv
  subst hig hhe
  simp only [sodium_hex2bin, sodium_hex2binBody, Hex2bin.contract, ReturnSpec.toContract,
    Hex2bin.spec]
  simp only [PairwiseDisjoint, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    forall_eq, or_false, and_true, imp_false, List.forall_mem_cons] at hdis
  simp only [RegionValid] at hhex hlpv hbinv
  obtain ⟨⟨hd1, hd2⟩, hd3, -⟩ := hdis
  clear hlen hpre
  obtain ⟨htl, hspec⟩ := hexDecode_spec_aux _ _ hdec
  have htextlen := region_length (state := γ) (base := hex) (length := hexLen) ⟨hhex.1, hhl0, hhex.2.2⟩
  wp_steps
  wp_while (fun τ => τ.loc "bin" = bin ∧ τ.loc "bin_maxlen" = binMax ∧ τ.loc "hex" = hex ∧
    τ.loc "hex_len" = hexLen ∧ τ.loc "ignore" = 0 ∧ τ.loc "bin_len" = lenPtr ∧
    τ.loc "hex_end" = 0 ∧ τ.loc "ret" = 0 ∧ τ.loc "brk" = 0 ∧
    ∃ k : Nat, (k : Int) ≤ hexLen ∧ τ.loc "hex_pos" = k ∧ τ.loc "bin_pos" = ((k / 2 : Nat) : Int) ∧
      τ.loc "state" = (if k % 2 = 0 then 0 else 255) ∧
      (k % 2 = 1 → ∃ high, hexValue ((region γ hex hexLen).getD (k - 1) 0) = some high ∧
        τ.loc "c_acc" = 16 * high) ∧
      τ.glob = withMemory γ (writeBlock (memory γ) bin (bytes.take (k / 2))))
  case init =>
    wp_eval
    refine ⟨0, by omega, rfl, rfl, rfl, by simp, ?_⟩
    simp only [Nat.zero_div, List.take_zero]
    rw [writeBlock_nil _ _ (by omega), withMemory_self]
  case guard =>
    rintro τ ⟨hb, hbm, hh, hhl, hig, hlp', hhe, hret, hbrk, k, hk, hpos, hbpos, hst, hacc, hg⟩
    wp_eval [hbrk]
  case body =>
    rintro τ ⟨hb, hbm, hh, hhl, hig, hlp', hhe, hret, hbrk, k, hk, hpos, hbpos, hst, hacc, hg⟩ hguard
    wp_eval [hbrk, hpos, hhl] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hj : k / 2 < bytes.length := by omega
    obtain ⟨hi, lo, hhi, hlo, hbyte⟩ := hspec (k / 2) hj
    have hacc' : k % 2 = 1 → τ.loc "c_acc" = 16 * hi := by
      intro hodd
      obtain ⟨high, hh1, hh2⟩ := hacc hodd
      rw [show k - 1 = 2 * (k / 2) by omega, hhi] at hh1
      cases hh1; exact hh2
    clear hacc
    have hcv : ∃ cv, hexValue ((region γ hex hexLen).getD k 0) = some cv := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · exact ⟨hi, by rw [show k = 2 * (k / 2) by omega]; exact hhi⟩
      · exact ⟨lo, by rw [show k = 2 * (k / 2) + 1 by omega]; exact hlo⟩
    obtain ⟨cv, hcv⟩ := hcv
    have hcr := hexValue_range hcv
    have hlenW : (writeBlock (memory γ) bin (bytes.take (k / 2))).length = (memory γ).length := by
      apply writeBlock_length; rw [List.length_take]; omega
    have hmemτ : τ.glob.arrs "mem" = writeBlock (memory γ) bin (bytes.take (k / 2)) := by
      rw [hg]; exact memory_withMemory _ _
    have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by rw [hmemτ, hlenW]
    have hread : (τ.glob.arrs "mem")[(hex + k).toNat]?.getD 0 = (region γ hex hexLen).getD k 0 := by
      rw [hmemτ, ← List.getD_eq_getElem?_getD, getD_writeBlock_outside,
        getD_region ⟨hhex.1, hhl0, hhex.2.2⟩ (by omega)]
      · rfl
      · rw [List.length_take]; omega
      · rw [List.length_take]; unfold Disjoint at hd1; omega
    have hb0 : 0 ≤ hex + (k : Int) := by omega
    have hb1 : (hex + (k : Int)).toNat < (memory γ).length := by omega
    generalize hCdef : (region γ hex hexLen).getD k 0 = C at hcv hcr hread
    refine WpD.lassign_seq (v := C) ?_ ?_
    · wp_eval_omega [hh, hpos, hlenτ]
      rw [hread]; exact Int.emod_eq_of_lt (by omega) (by omega)
    refine WpD.lassign_seq (by wp_value) ?_
    refine WpD.lassign_seq (by wp_value) ?_
    refine WpD.lassign_seq (by wp_value) ?_
    refine WpD.lassign_seq (by wp_value) ?_
    refine WpD.ite_false ?_ ?_
    · wp_eval
      have hs : (hexValue C).isSome := by rw [hcv]; rfl
      revert hs
      byte_dec C
    refine WpD.lassign_seq (v := cv) ?_ ?_
    · wp_eval
      rw [show cv = (hexValue C).getD 0 by rw [hcv]; rfl]
      have hs : (hexValue C).isSome := by rw [hcv]; rfl
      revert hs
      byte_dec C
    refine WpD.ite_false ?_ ?_
    · wp_eval [hbm, hbpos]
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
    · -- even: the high digit goes to `c_acc`
      simp only [hpar, ite_true] at hst
      refine WpD.ite_true_seq (by wp_eval [hst]) ?_
      refine WpD.lassign_seq (v := 16 * cv) ?_ ?_
      · wp_eval
        simp (disch := omega) only [Int.emod_eq_of_lt]
        omega
      refine WpD.lassign_seq (v := 255) (by wp_eval [hst]) ?_
      refine WpD.lassign (v := k + 1) ?_ ?_
      · wp_eval [hpos]
        simp (disch := omega) only [Int.emod_eq_of_lt]
      wp_eval
      refine ⟨hb, hbm, hh, hhl, hig, hlp', hhe, hret, hbrk, k + 1, by omega, by push_cast; rfl,
        ?_, ?_, ?_, ?_⟩
      · rw [hbpos]; congr 1; omega
      · rw [if_neg (by omega)]
      · intro _
        refine ⟨cv, ?_, rfl⟩
        simp only [Nat.add_sub_cancel]
        rw [← List.getD_eq_getElem?_getD, hCdef]; exact hcv
      · rw [hg, show (k + 1) / 2 = k / 2 by omega]
    · -- odd: the byte is stored
      simp only [hpar] at hst
      have hacc2 := hacc' hpar
      have hcvlo : cv = lo := by
        rw [show 2 * (k / 2) + 1 = k by omega, hCdef, hcv] at hlo
        cases hlo; rfl
      subst hcvlo
      have hhr := hexValue_range hhi
      refine WpD.ite_false_seq (by wp_eval [hst]) ?_
      refine WpD.seq_assoc ?_
      refine WpD.store_seq (i := bin + (k / 2 : Nat)) (v := bytes.getD (k / 2) 0) ?_ ?_ (by omega) ?_ ?_
      · wp_eval [hb, hbpos]
      · wp_eval [hacc2]
        rw [← List.getD_eq_getElem?_getD, hbyte]
        obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hhr.2.2.1
        obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hcr.2.2.1
        simp (disch := omega) only [Int.emod_eq_of_lt]
        have e1 : (16 * (a : Int)).toNat = 16 * a := by omega
        simp only [e1, Int.toNat_natCast]
        rw [or_nibble a (by omega) b (by omega)]
        omega
      · wp_eval [hlenτ]; omega
      refine WpD.lassign_seq (v := (k / 2 : Nat) + 1) ?_ ?_
      · wp_eval [hbpos]
        simp (disch := omega) only [Int.emod_eq_of_lt]
      refine WpD.lassign_seq (v := 0) (by wp_eval [hst]) ?_
      refine WpD.lassign (v := k + 1) ?_ ?_
      · wp_eval [hpos]
        simp (disch := omega) only [Int.emod_eq_of_lt]
      wp_eval
      refine ⟨hb, hbm, hh, hhl, hig, hlp', hhe, hret, hbrk, k + 1, by omega, by push_cast; rfl,
        ?_, ?_, ?_, ?_⟩
      · rw [show (k + 1) / 2 = k / 2 + 1 by omega]; push_cast; rfl
      · rw [if_pos (by omega)]
      · intro h; omega
      · rw [hmemτ, show (k + 1) / 2 = k / 2 + 1 by omega, take_succ_getD hj, hg]
        have e2 : (bin + ((k / 2 : Nat) : Int)).toNat = bin.toNat + (bytes.take (k / 2)).length := by
          rw [List.length_take]; omega
        rw [e2, writeBlock_snoc (by rw [List.length_take]; omega)]
        simp only [withMemory, Globals.putArr, Lib.upd_upd_same, List.getD_eq_getElem?_getD]
  case exit =>
    rintro τ ⟨hb, hbm, hh, hhl, hig, hlp', hhe, hret, hbrk, k, hk, hpos, hbpos, hst, hacc, hg⟩ hguard
    clear hacc
    wp_eval [hbrk, hpos, hhl] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hkl : k = 2 * bytes.length := by omega
    subst hkl
    simp only [Nat.mul_mod_right, ite_true] at hst
    simp only [show 2 * bytes.length / 2 = bytes.length by omega, List.take_length] at hbpos hg
    have hlenW : (writeBlock (memory γ) bin bytes).length = (memory γ).length := by
      apply writeBlock_length; omega
    have hmemτ : τ.glob.arrs "mem" = writeBlock (memory γ) bin bytes := by
      rw [hg]; exact memory_withMemory _ _
    have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by rw [hmemτ, hlenW]
    have hlp2 : lenPtr.toNat < (τ.glob.arrs "mem").length := by rw [hlenτ]; omega
    refine WpD.ite_false_seq (by wp_eval [hst]) (WpD.skip_seq ?_)
    refine WpD.ite_false_seq (by wp_eval [hret]) (WpD.skip_seq ?_)
    refine WpD.ite_false_seq (by wp_eval [hhe]) ?_
    refine WpD.ite_false_seq (by wp_eval [hpos, hhl]; omega) (WpD.skip_seq ?_)
    refine WpD.ite_true_seq (by wp_eval [hlp']; omega) ?_
    refine WpD.store_seq (i := lenPtr) (v := bytes.length) (by wp_eval [hlp']) (by wp_eval [hbpos])
      (by omega) hlp2 ?_
    refine WpD.retv (v := 0) (by wp_eval [hret]) ?_
    wp_eval
    refine ⟨bytes, hdec, ?_⟩
    rw [hmemτ, hg]
    simp only [withMemory, Globals.putArr, Lib.upd_upd_same]

end SodiumRef

theorem sodium_sodium_hex2bin_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.Hex2bin.contract Sodium.Specs.library.table "sodium_hex2bin" :=
  SodiumRef.hex2bin_ok
