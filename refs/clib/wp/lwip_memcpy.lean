open LHL.WP LHL.Bench.Clib.Lwip LHL.Bench.Clib.Lwip.TCB
  LHL.Bench.Clib.Lwip.IntermediateSpecs

abbrev TL : ProcTable := Lwip.Specs.library.table

abbrev GL : Contracts := specContracts TL Lwip.Specs.contractTable

theorem ifNeg {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem ifPos {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem writeBlock_length {M xs : List Int} {b : Int} (hfit : b.toNat + xs.length ≤ M.length) :
    (writeBlock M b xs).length = M.length := by
  simp only [writeBlock, List.length_append, List.length_take, List.length_drop]
  omega

theorem getD_writeBlock {M xs : List Int} {b : Int} (hfit : b.toNat + xs.length ≤ M.length)
    (a : Nat) : (writeBlock M b xs)[a]?.getD 0 =
      if b.toNat ≤ a ∧ a < b.toNat + xs.length then xs[a - b.toNat]?.getD 0 else M[a]?.getD 0 := by
  simp only [writeBlock, Lib.getD_append, Lib.getD_take, Lib.getD_drop, List.length_append,
    List.length_take]
  have hm : min b.toNat M.length = b.toNat := by omega
  rw [hm]
  by_cases h1 : a < b.toNat
  · simp [h1, show ¬ (b.toNat ≤ a) by omega]
    intro h; omega
  · by_cases h2 : a < b.toNat + xs.length
    · simp [h1, h2, show b.toNat ≤ a by omega]
    · simp [h2]
      rw [show b.toNat + xs.length + (a - (b.toNat + xs.length)) = a by omega]

theorem getD_writeBlock_out {M xs : List Int} {b : Int} (hfit : b.toNat + xs.length ≤ M.length)
    {a : Nat} (h : a < b.toNat ∨ b.toNat + xs.length ≤ a) :
    (writeBlock M b xs)[a]?.getD 0 = M[a]?.getD 0 := by
  rw [getD_writeBlock hfit, ifNeg (by omega)]

theorem writeBlock_nil {M : List Int} {b : Int} (hfit : b.toNat ≤ M.length) :
    writeBlock M b [] = M := by
  simp [writeBlock]

theorem writeBlock_snoc {M xs : List Int} {b d : Int} (hfit : b.toNat + xs.length + 1 ≤ M.length) :
    (writeBlock M b xs).set (b.toNat + xs.length) d = writeBlock M b (xs ++ [d]) := by
  apply Lib.ext_getD
  · rw [List.length_set, writeBlock_length (by omega), writeBlock_length (by simp; omega)]
  · intro a _
    rw [Lib.getD_set, getD_writeBlock (by omega), getD_writeBlock (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, Lib.getD_append]
    by_cases h1 : b.toNat + xs.length = a
    · subst h1; simp [writeBlock_length (show b.toNat + xs.length ≤ M.length by omega)]; omega
    · simp only [h1, false_and, ite_false]
      by_cases h2 : b.toNat ≤ a ∧ a < b.toNat + xs.length
      · simp [h2, show b.toNat ≤ a ∧ a < b.toNat + (xs.length + 1) by omega,
          show a - b.toNat < xs.length by omega]
      · rw [ifNeg h2, ifNeg (by omega)]

theorem norm_eq (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal

theorem memcpy_wp : ProcWp GL Memcpy.contract TL "memcpy" := by
  refine ⟨Memory.memcpy, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hlen with
  | [dest, src, n], hl =>
  clear hl hlen
  simp only [Memcpy.contract, Memcpy.spec, VoidSpec.toContract, Contract.void] at hpre ⊢
  obtain ⟨⟨hn0, hn1⟩, ⟨hd0, -, hdl⟩, ⟨hs0, -, hsl⟩, hdis⟩ := hpre
  simp only [memory, Disjoint] at *
  rw [show calleeEntry γ Memory.memcpy [dest, src, n] =
    ⟨γ, assignParams ["dest", "src", "n"] [dest, src, n]⟩ from rfl]
  simp only [Memory.memcpy, Memory.memcpyBody]
  generalize hM : γ.arrs "mem" = M at *
  generalize hD : (region γ src n).map (BV.norm 8) = D
  have hDl : D.length = n.toNat := by
    rw [← hD, List.length_map]; simp only [region, memory, hM, List.length_take, List.length_drop]; omega
  have hDr : ∀ t : Nat, t < n.toNat → D[t]?.getD 0 = M[(src + t).toNat]?.getD 0 % 256 := by
    intro t ht
    rw [← hD, Lib.getD_map, ifPos (by simp only [region, memory, hM, List.length_take, List.length_drop]; omega)]
    simp only [region, memory, hM, Lib.getD_take, ifPos (show t < n.toNat by omega), Lib.getD_drop, norm_eq]
    congr 3; omega
  wp_step
  wp_while (fun τ => ∃ t : Nat, t ≤ n.toNat ∧ τ.glob = { γ with arrs := upd γ.arrs "mem" (writeBlock M dest (D.take t)) } ∧
    τ.loc "i" = t ∧ τ.loc "dest" = dest ∧ τ.loc "src" = src ∧ τ.loc "n" = n)
  case init =>
    refine ⟨0, by omega, ?_, by wp_eval; rfl, by wp_eval, by wp_eval, by wp_eval⟩
    rw [List.take_zero, writeBlock_nil (show dest.toNat ≤ M.length by omega), ← hM]
    simp only [State.updLocal, Lib.upd_eta]
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨t, ht, hg, hi, hdst, hsrc, hn⟩ hgd
    have hmem : τ.glob.arrs "mem" = writeBlock M dest (D.take t) := by rw [hg]; simp [upd]
    have hwl : (writeBlock M dest (D.take t)).length = M.length := writeBlock_length (by simp; omega)
    wp_eval [hi, hn] at hgd
    have htn : t < n.toNat := by omega
    have hrd : (writeBlock M dest (D.take t))[(src + t).toNat]?.getD 0 = M[(src + t).toNat]?.getD 0 :=
      getD_writeBlock_out (by simp; omega) (by simp; omega)
    refine WpD.store_seq (by wp_value [hdst, hi]) (by wp_value [hsrc, hi, hmem, hwl, hrd]) (by omega)
      (by wp_eval [hmem, hwl]; omega) ?_
    refine WpD.lassign (by wp_value [hi]) ⟨t + 1, htn, ?_, ?_, ?_⟩
    · simp only [State.updLocal, State.updArr, hg, hmem, Lib.upd_upd_same]
      congr 2
      rw [Lib.take_succ_getD (by omega), ← writeBlock_snoc (by simp; omega), hDr t htn]
      congr 1
      · simp; omega
    · wp_eval; omega
    · wp_eval [hdst, hsrc, hn]
  case exit =>
    rintro τ ⟨t, ht, hg, hi, hdst, hsrc, hn⟩ hgd
    wp_eval [hi, hn] at hgd
    have : t = n.toNat := by omega
    subst this
    simp only [withMemory, Globals.putArr, hg, ← hDl, List.take_length, hM]

theorem lwip_memcpy_ok :
    LHL.WP.ProcWp (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable) Lwip.IntermediateSpecs.Memcpy.contract Lwip.Specs.library.table "memcpy" :=
  memcpy_wp
