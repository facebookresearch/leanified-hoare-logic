/-! Reference proof for `sodium_strlen` (extracted from the `sodiumMain` reference). -/
namespace SodiumRef
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Sodium LHL.Bench.Clib.Sodium.IntermediateSpecs
  LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format

abbrev P : Program := Specs.library
abbrev Γ : Contracts := specContracts P.table Specs.contractTable

theorem norm8 (x : Int) : BV.norm 8 x = x % 256 := Lib.val_ofVal

theorem strlen_ok : ProcWp Γ Strlen.contract P.table "strlen" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hpre with
  | [s], ⟨L, ⟨hs0, hL0, hsL, hnz, hz⟩, hL⟩ =>
  simp only [strlen, strlenBody, Strlen.contract, ReturnSpec.toContract, Strlen.spec]
  simp only [cell, memory, norm8] at hnz hz hsL
  wp_step
  wp_while (fun τ => τ.glob = γ ∧ τ.loc "s" = s ∧ 0 ≤ τ.loc "n" ∧ τ.loc "n" ≤ L)
  case init => wp_eval; omega
  case guard =>
    rintro τ ⟨hg, hs, hn0, hn1⟩
    subst hg
    wp_eval [hs]
    omega
  case body =>
    rintro τ ⟨hg, hs, hn0, hn1⟩ hb
    subst hg
    wp_eval_omega [hs] at hb
    have hlt : τ.loc "n" < L := by
      rcases (by omega : τ.loc "n" < L ∨ τ.loc "n" = L) with h | h
      · exact h
      · rw [h] at hb; simp only [List.getD_eq_getElem?_getD] at hz; exact absurd hz hb
    wp_vc
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    exact ⟨hs, by omega, by omega⟩
  case exit =>
    rintro τ ⟨hg, hs, hn0, hn1⟩ hb
    subst hg
    wp_eval_omega [hs] at hb
    have heq : τ.loc "n" = L := by
      rcases (by omega : τ.loc "n" < L ∨ τ.loc "n" = L) with h | h
      · have := hnz (τ.loc "n") hn0 h
        simp only [List.getD_eq_getElem?_getD] at this
        exact absurd hb this
      · exact h
    wp_vc
    simp only [CString, memory]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · simpa [cell, memory, norm8, heq] using hnz
    · simpa [cell, memory, norm8, heq] using hz

end SodiumRef

theorem sodium_strlen_ok :
    LHL.WP.ProcWp (specContracts Sodium.Specs.library.table Sodium.Specs.contractTable) Sodium.IntermediateSpecs.Strlen.contract Sodium.Specs.library.table "strlen" :=
  SodiumRef.strlen_ok
