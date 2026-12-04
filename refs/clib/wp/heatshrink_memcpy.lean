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

theorem getD_writeBlock_outside {contents cells : List Int} {base : Int} {address : Nat}
    (fits : base.toNat + cells.length ≤ contents.length)
    (outside : address < base.toNat ∨ base.toNat + cells.length ≤ address) :
    (writeBlock contents base cells)[address]?.getD 0 = contents[address]?.getD 0 := by
  have takeLength : (contents.take base.toNat).length = base.toNat := by
    simp only [List.length_take]; omega
  simp only [writeBlock]
  rcases outside with below | above
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt below]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega),
      List.length_append, takeLength, List.getElem?_drop]
    congr 2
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

theorem region_getD {state : Globals} {src n : Int} {i : Nat} (hi : i < n.toNat) (h0 : 0 ≤ src) :
    (region state src n)[i]?.getD 0 = (memory state)[(src + i).toNat]?.getD 0 := by
  simp only [region, Lib.getD_take, if_pos hi, Lib.getD_drop]
  congr 2; omega

theorem region_length {state : Globals} {src n : Int} (h : RegionValid state src n) :
    (region state src n).length = n.toNat := by
  obtain ⟨h0, h1, h2⟩ := h
  simp [region]; omega

/-- The forward copy loop of `memcpy` and `memmove`: the first `i` cells of the
copy are written; reads of the source are unaffected. -/
theorem copy_take_succ {state : Globals} {src n : Int} {i : Nat} (hv : RegionValid state src n)
    (hi : i < n.toNat) :
    ((region state src n).map (BV.norm 8)).take (i + 1) =
      ((region state src n).map (BV.norm 8)).take i ++
        [(memory state)[(src + i).toNat]?.getD 0 % 256] := by
  rw [Lib.take_succ_getD (by simp [region_length hv]; omega), Lib.getD_map,
    if_pos (by rw [region_length hv]; omega), region_getD hi hv.1, bvN_def]; rfl

theorem memcpy_wp : ProcWp CT Memcpy.contract PT "memcpy" := by
  refine ⟨_, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  simp only [Memcpy.contract, VoidSpec.toContract, Memcpy.spec, void_pre] at hpre ⊢
  split at hpre
  · rename_i dst src n
    obtain ⟨⟨hn0, hn⟩, hvd, hvs, hdis⟩ := hpre
    have hd0 := hvd.1
    have hdfit := hvd.2.2
    have hs0 := hvs.1
    have hsfit := hvs.2.2
    simp only [Memory.memcpy, Memory.memcpyBody]
    wp_step
    wp_while_framed (fun τ => 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ n ∧
      τ.glob = withMemory γ (writeBlock (memory γ) dst
        (((region γ src n).map (BV.norm 8)).take (τ.loc "i").toNat)))
    case init =>
      wp_eval
      refine ⟨by omega, ?_⟩
      simp [writeBlock, withMemory_self]
    case guard => intro τ _ _; exact ⟨_, rfl⟩
    case body =>
      intro τ ⟨hi0, hin, hg⟩ hA hb
      have hd : τ.loc "dest" = dst := by have := hA.loc "dest" rfl; wp_eval at this; exact this
      have hs : τ.loc "src" = src := by have := hA.loc "src" rfl; wp_eval at this; exact this
      have hn' : τ.loc "n" = n := by have := hA.loc "n" rfl; wp_eval at this; exact this
      have hm := mem_of_glob hg
      have htl : (((region γ src n).map (BV.norm 8)).take (τ.loc "i").toNat).length =
          (τ.loc "i").toNat := by simp [region_length hvs]; omega
      have hlenm : (τ.glob.arrs "mem").length = (memory γ).length := by
        rw [hm, writeBlock_length]; rw [htl]; omega
      wp_eval [hn'] at hb
      have hilt : τ.loc "i" < n := by
        rw [Int.emod_eq_of_lt hi0 (by omega), Int.emod_eq_of_lt hn0 (by omega)] at hb; exact hb
      have hread : (τ.glob.arrs "mem")[(src + τ.loc "i").toNat]?.getD 0 =
          (memory γ)[(src + τ.loc "i").toNat]?.getD 0 := by
        rw [hm]; apply getD_writeBlock_outside (by rw [htl]; omega)
        unfold Disjoint at hdis; rw [htl]; omega
      refine WpD.store_seq (i := dst + τ.loc "i")
        (v := (memory γ)[(src + τ.loc "i").toNat]?.getD 0 % 256) (by wp_eval [hd])
        (by wp_eval [hs]; exact ⟨⟨by omega, by omega⟩, by rw [hread]⟩) (by omega) (by rw [hlenm]; omega) ?_
      refine WpD.lassign (v := τ.loc "i" + 1) (by wp_eval; exact Int.emod_eq_of_lt (by omega) (by omega)) ?_
      wp_eval
      refine ⟨by omega, by omega, ?_⟩
      apply glob_put hg |>.trans
      rw [hm, show (dst + τ.loc "i").toNat = dst.toNat + (((region γ src n).map (BV.norm 8)).take (τ.loc "i").toNat).length by
        rw [htl]; omega, writeBlock_snoc (by rw [htl]; omega),
        show (τ.loc "i" + 1).toNat = (τ.loc "i").toNat + 1 by omega,
        copy_take_succ hvs (by omega), show src + ((τ.loc "i").toNat : Int) = src + τ.loc "i" by omega]
    case exit =>
      intro τ ⟨hi0, hin, hg⟩ hA hb
      have hn' : τ.loc "n" = n := by have := hA.loc "n" rfl; wp_eval at this; exact this
      wp_eval [hn'] at hb
      have hieq : τ.loc "i" = n := by
        rw [Int.emod_eq_of_lt hi0 (by omega), Int.emod_eq_of_lt hn0 (by omega)] at hb; omega
      simp only [void_post_ok]; rw [hg, hieq, List.take_of_length_le (by simp [region_length hvs])]
  · exact hpre.elim

end HS

theorem heatshrink_memcpy_ok :
    LHL.WP.ProcWp (specContracts Heatshrink.Specs.library.table Heatshrink.Specs.contractTable) Heatshrink.IntermediateSpecs.Memcpy.contract Heatshrink.Specs.library.table "memcpy" :=
  HS.memcpy_wp
