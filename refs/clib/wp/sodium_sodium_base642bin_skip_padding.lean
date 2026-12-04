/-! Reference proof for `sodium_sodium_base642bin_skip_padding` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem memory_withMemory (state : Globals) (c : List Int) : memory (withMemory state c) = c := by
  simp [memory, withMemory, Globals.putArr, upd]

theorem withMemory_self (state : Globals) : withMemory state (memory state) = state := by
  simp only [withMemory, Globals.putArr, memory, Lib.upd_eta]

theorem skipPadding_ok : ProcWp Γ SkipPadding.contract P.table "_sodium_base642bin_skip_padding" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [b64, b64Len, posPtr, ignore, pad],
    ⟨hig, ⟨hl0, hl1⟩, ⟨hp0, hp1⟩, hpv, hc0, hcl, hrv, hdis, hpad⟩ =>
  simp only at hig hpv hc0 hcl hrv hdis hpad
  subst hig
  simp only [RegionValid, Disjoint, cell, memory] at hpv hc0 hcl hrv hdis hpad
  clear hlen hpre
  simp only [«_sodium_base642bin_skip_padding», «_sodium_base642bin_skip_paddingBody»,
    SkipPadding.contract, ReturnSpec.toContract, SkipPadding.spec]
  generalize hp0def : (γ.arrs "mem").getD posPtr.toNat 0 = p0 at hc0 hcl hrv hdis hpad
  wp_while (fun τ => τ.loc "b64" = b64 ∧ τ.loc "b64_len" = b64Len ∧ τ.loc "b64_pos_p" = posPtr ∧
    τ.loc "ignore" = 0 ∧ ∃ j : Nat, (j : Int) ≤ pad ∧ τ.loc "padding_len" = pad - j ∧
      τ.glob = withMemory γ ((memory γ).set posPtr.toNat (p0 + j)))
  case init =>
    refine ⟨rfl, rfl, rfl, rfl, 0, by omega, by wp_eval; omega, ?_⟩
    have : (memory γ).set posPtr.toNat p0 = memory γ := by
      rw [← hp0def, List.getD_eq_getElem?_getD]; exact Lib.set_getD_self
    simp only [Int.natCast_zero, Int.add_zero]; rw [this, withMemory_self]; rfl
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨hb, hbl, hpp, hig, j, hj, hpl, hg⟩ hguard
    wp_eval [hpl] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hmemτ : τ.glob.arrs "mem" = (memory γ).set posPtr.toNat (p0 + j) := by
      rw [hg]; exact memory_withMemory _ _
    have hlenτ : (τ.glob.arrs "mem").length = (memory γ).length := by rw [hmemτ, List.length_set]
    have hr1 : (τ.glob.arrs "mem")[posPtr.toNat]?.getD 0 = p0 + j := by
      rw [hmemτ]; exact Lib.getD_set_self (by simp only [memory]; omega)
    have hr2 : (τ.glob.arrs "mem")[(b64 + (p0 + j)).toNat]?.getD 0 = 61 := by
      rw [hmemτ, Lib.getD_set_ne (by omega)]
      have := hpad j (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD] at this
      simp only [memory]; rw [← Int.add_assoc]; exact this
    have hpl0 : (posPtr.toNat) < (memory γ).length := by simp only [memory]; omega
    have hpl1 : (b64 + (p0 + j)).toNat < (memory γ).length := by simp only [memory]; omega
    refine WpD.ite_false_seq ?_ (WpD.skip_seq ?_)
    · wp_eval_omega [hbl, hpp, hlenτ]
      rw [hr1]; omega
    refine WpD.lassign_seq (v := 61) ?_ ?_
    · wp_eval_omega [hb, hpp, hlenτ, hr1]
      rw [hr2]; decide
    refine WpD.ite_true_seq (by wp_eval) ?_
    refine WpD.lassign_seq (v := pad - (j + 1 : Nat)) ?_ ?_
    · wp_eval [hpl]
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    refine WpD.store (i := posPtr) (v := p0 + (j + 1 : Nat)) (by wp_eval [hpp]) ?_ hpv.1 (by
      wp_eval [hlenτ]; omega) ?_
    · wp_eval_omega [hpp, hlenτ, hr1]
      simp (disch := omega) only [Int.emod_eq_of_lt]
      omega
    wp_eval
    refine ⟨hb, hbl, hpp, hig, j + 1, by omega, rfl, ?_⟩
    rw [hmemτ, hg]
    simp only [withMemory, Globals.putArr, Lib.upd_upd_same, memory_withMemory, Lib.set_set_same]
  case exit =>
    rintro τ ⟨hb, hbl, hpp, hig, j, hj, hpl, hg⟩ hguard
    wp_eval [hpl] at hguard
    simp (disch := omega) only [Int.emod_eq_of_lt] at hguard
    have hjp : (j : Int) = pad := by omega
    refine WpD.retv (v := 0) rfl ?_
    wp_eval
    rw [hg, hjp]
    simp only [setCell, cell, memory, ← hp0def]

end SodiumRef

theorem sodium_sodium_base642bin_skip_padding_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.SkipPadding.contract Sodium.Specs.library.table "_sodium_base642bin_skip_padding" :=
  SodiumRef.skipPadding_ok
