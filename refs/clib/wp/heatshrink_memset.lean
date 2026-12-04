set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace HS
open LHL.WP LHL.Bench.Clib LHL.Bench.Clib.Heatshrink LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs

abbrev PT : ProcTable := LHL.Bench.Clib.Heatshrink.Specs.library.table

abbrev CT : Contracts := specContracts PT Specs.contractTable

theorem bvN_def (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal

theorem memory_withMemory (state : Globals) (c : List Int) : memory (withMemory state c) = c := by
  simp [memory, withMemory, Globals.putArr, upd]

theorem withMemory_self (state : Globals) : withMemory state (memory state) = state := by
  simp only [withMemory, Globals.putArr, memory]
  congr 1; funext a; simp only [upd]; split <;> simp_all

theorem writeBlock_length {contents cells : List Int} {base : Int}
    (fits : base.toNat + cells.length ≤ contents.length) :
    (writeBlock contents base cells).length = contents.length := by
  unfold writeBlock
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem writeBlock_snoc {m l : List Int} {s : Int} {v : Int}
    (fit : s.toNat + l.length + 1 ≤ m.length) :
    (writeBlock m s l).set (s.toNat + l.length) v = writeBlock m s (l ++ [v]) := by
  apply List.ext_getElem?
  intro k
  have prefixLength : min s.toNat m.length = s.toNat := by omega
  simp only [writeBlock, List.getElem?_set, List.getElem?_append, List.length_append,
    List.length_take, List.getElem?_take, List.getElem?_drop, List.length_drop,
    prefixLength, List.length_cons, List.length_nil, List.getElem?_cons, List.getElem?_nil]
  repeat' split
  all_goals first | rfl | omega | (congr 2; omega) | simp_all | skip
  all_goals omega

theorem glob_put {g γ : GlobalState} {m X : List Int} (h : g = withMemory γ m) :
    ({ vars := g.vars, arrs := upd g.arrs "mem" X } : GlobalState) = withMemory γ X := by
  subst h; simp [withMemory, Globals.putArr, Lib.upd_upd_same]

theorem mem_of_glob {g γ : GlobalState} {m : List Int} (h : g = withMemory γ m) :
    g.arrs "mem" = m := by
  have := congrArg memory h; rwa [memory_withMemory] at this

theorem memset_wp : ProcWp CT Memset.contract PT "memset" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [Memset.contract, VoidSpec.toContract, Memset.spec, void_pre] at hpre ⊢
  split at hpre
  · rename_i s c n
    obtain ⟨⟨hn0, hn⟩, hs0, -, hfit⟩ := hpre
    simp only [Memory.memset, Memory.memsetBody]
    wp_step
    wp_while_framed (fun τ => 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ n ∧
      τ.glob = withMemory γ (writeBlock (memory γ) s (List.replicate (τ.loc "i").toNat (c % 256))))
    case init =>
      wp_eval
      refine ⟨by omega, ?_⟩
      simp [writeBlock, withMemory_self]
    case guard => intro τ _ _; exact ⟨_, rfl⟩
    case body =>
      intro τ ⟨hi0, hin, hg⟩ hA hb
      have hs : τ.loc "s" = s := by have := hA.loc "s" rfl; wp_eval at this; exact this
      have hc : τ.loc "c" = c := by have := hA.loc "c" rfl; wp_eval at this; exact this
      have hn' : τ.loc "n" = n := by have := hA.loc "n" rfl; wp_eval at this; exact this
      have hm := mem_of_glob hg
      have hlenm : (τ.glob.arrs "mem").length = (memory γ).length := by
        rw [hm, writeBlock_length]; simp; omega
      wp_eval [hn'] at hb
      have hilt : τ.loc "i" < n := by
        rw [Int.emod_eq_of_lt hi0 (by omega), Int.emod_eq_of_lt hn0 (by omega)] at hb; exact hb
      refine WpD.store_seq (i := s + τ.loc "i") (v := c % 256) (by wp_eval [hs]) (by wp_eval [hc])
        (by omega) (by rw [hlenm]; omega) ?_
      refine WpD.lassign (v := τ.loc "i" + 1) (by wp_eval; exact Int.emod_eq_of_lt (by omega) (by omega)) ?_
      wp_eval
      refine ⟨by omega, by omega, ?_⟩
      apply glob_put hg |>.trans
      rw [hm, show (s + τ.loc "i").toNat = s.toNat + (List.replicate (τ.loc "i").toNat (c % 256)).length by
        simp; omega, writeBlock_snoc (by simp; omega), ← List.replicate_succ']
      congr 3; omega
    case exit =>
      intro τ ⟨hi0, hin, hg⟩ hA hb
      have hn' : τ.loc "n" = n := by have := hA.loc "n" rfl; wp_eval at this; exact this
      wp_eval [hn'] at hb
      have hieq : τ.loc "i" = n := by
        rw [Int.emod_eq_of_lt hi0 (by omega), Int.emod_eq_of_lt hn0 (by omega)] at hb; omega
      simp only [void_post_ok]; rw [hg, hieq, bvN_def]; rfl
  · exact hpre.elim

end HS

theorem heatshrink_memset_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.Memset.contract Heatshrink.Specs.library.table "memset" :=
  HS.memset_wp
