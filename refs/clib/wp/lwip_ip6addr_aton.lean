open LHL.WP LHL.Bench.Clib.Lwip LHL.Bench.Clib.Lwip.TCB
  LHL.Bench.Clib.Lwip.IntermediateSpecs

abbrev TL : ProcTable := Lwip.Specs.library.table

macro "ra" : tactic => `(tactic| repeat (refine WpD.seq_assoc ?_))

abbrev GL : Contracts := specContracts TL Lwip.Specs.contractTable

theorem upd_self_of {α β : Type} [DecidableEq α] {f : α → β} {a : α} {v : β} (h : f a = v) :
    upd f a v = f := by
  subst h; exact Lib.upd_eta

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

theorem norm_eq (w : Nat) (v : Int) : BV.norm w v = v % 2 ^ w := Lib.val_ofVal

theorem bt_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_add]

theorem bt_sub (w : Nat) (a b : Int) : BV.binaryTotal w .sub a b = (a - b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_sub]

theorem bt_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_or]

theorem bt_and (w : Nat) (a b : Int) :
    BV.binaryTotal w .and a b = (((a % 2 ^ w).toNat &&& (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_and]

theorem bt_shl (w : Nat) (a b : Int) :
    BV.binaryTotal w .shl a b = a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_shl]

theorem rel_ult (w : Nat) (a b : Int) : BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) :=
  Lib.bvCmp_ult

theorem textAt_cells (M : List Int) (cp : Int) (hcp : 0 ≤ cp)
    (hlt : cp.toNat + ((M.drop cp.toNat).takeWhile (· ≠ 0)).length < M.length) (k : Nat)
    (hk : k ≤ ((M.drop cp.toNat).takeWhile (· ≠ 0)).length) :
    M[(cp + k).toNat]?.getD 0 = (((M.drop cp.toNat).takeWhile (· ≠ 0)).drop k).headD 0 := by
  generalize hL : M.drop cp.toNat = L at hlt hk
  have hLlen : L.length = M.length - cp.toNat := by rw [← hL, List.length_drop]
  have hread : M[(cp + k).toNat]?.getD 0 = L[k]?.getD 0 := by
    rw [← hL, Lib.getD_drop]; congr 2; omega
  rw [hread]
  have hsplit : L = L.takeWhile (· ≠ 0) ++ L.dropWhile (· ≠ 0) :=
    (List.takeWhile_append_dropWhile).symm
  generalize hT : L.takeWhile (· ≠ 0) = T at hsplit hk hlt ⊢
  generalize hDr : L.dropWhile (· ≠ 0) = Dr at hsplit
  have hhead : ∀ hne : Dr ≠ [], ¬ (Dr.head hne ≠ 0) := by
    intro hne; subst hDr; simpa using List.head_dropWhile_not (fun x => decide (x ≠ 0)) (l := L) hne
  rw [hsplit, Lib.getD_append]
  rcases Nat.lt_or_ge k T.length with h | h
  · rw [ifPos h, List.headD_eq_head?_getD, List.head?_drop]
  · have hk' : k = T.length := by omega
    subst hk'
    rw [List.drop_length, ifNeg (by omega), Nat.sub_self]
    have hne : Dr ≠ [] := by
      intro he
      have := congrArg List.length hsplit
      rw [he, List.append_nil] at this
      omega
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    have := hhead hne
    subst hx
    simp at this
    simp [this]

theorem textAt_nz (M : List Int) (cp : Int) : ∀ x ∈ (M.drop cp.toNat).takeWhile (· ≠ 0), x ≠ 0 := by
  intro x hx
  have h := List.all_takeWhile (p := fun x : Int => decide (x ≠ 0)) (l := M.drop cp.toNat)
  rw [List.all_eq_true] at h
  simpa using h x hx

theorem retv_seq {F : ProcTable} {Γ : Contracts} {e : Expr} {c : Cmd} {Q : Exit → Prop} {σ : State}
    {v : Int} (h : evalExpr e σ = .ok v) (hq : Q (.ret (some v) σ)) : WpD F Γ (.seq (.retv e) c) Q σ :=
  WpD.seq (fun _ => False) (WpD.retv h hq) (fun _ h => h.elim)

/-- Closes `(if A then decide B else false) = b`-style guards by cases and `omega`. -/
macro "guard_omega" : tactic => `(tactic| (repeat' split) <;>
  (try simp only [decide_eq_false_iff_not, decide_eq_true_eq, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, Bool.not_eq_true, Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true] at *) <;> omega)

theorem htonl_call {σ : State} {rest : Cmd} {Q : Exit → Prop} (x : Var) (e : Expr) (w : Int)
    (he : evalExpr e σ = .ok w) (k : WpD TL GL rest Q (σ.updLocal x (htonl w))) :
    WpD TL GL (x ::= CALL "lwip_htonl" [e] ;; rest) Q σ := by
  wp_call
  case ha => show evalArgs [e] σ = .ok [w]; simp [evalArgs, he]
  case hlen => rfl
  case pre => trivial
  case post =>
  rintro v γ' ⟨rfl, rfl⟩
  exact k

theorem band_low (x : Int) (n : Nat) (hd : (2 : Int) ^ n ∣ 2 ^ 32) :
    (((x % 2 ^ 32).toNat &&& (2 ^ n - 1) : Nat) : Int) = x % 2 ^ n := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have h0 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  rw [Int.natCast_emod, Int.toNat_of_nonneg h0]
  push_cast
  exact Int.emod_emod_of_dvd x hd

theorem band_1 (x : Int) : (((x % 4294967296).toNat &&& 1 : Nat) : Int) = x % 2 :=
  band_low x 1 ⟨2147483648, by decide⟩

structure AEnv (γ : GlobalState) (cp addr : Int) (text cells M : List Int) (h : Int) : Prop where
  hM : γ.arrs "mem" = M
  hh : γ.vars "heap_top" = h
  htext : (M.drop cp.toNat).takeWhile (· ≠ 0) = text
  hcells : (M.drop addr.toNat).take 4 = cells
  hcp : 0 ≤ cp
  hcph : cp + text.length + 1 ≤ h
  ha1 : 1 ≤ addr
  hah : addr + 4 ≤ h
  hdis : cp + text.length + 1 ≤ addr ∨ addr + 4 ≤ cp
  hcap : γ.vars "mem_cap" = M.length
  hh0 : 0 ≤ h
  hroom : h + 5 ≤ M.length

/-- The function's post on the generalized vocabulary. -/
def AQ (γ : GlobalState) (addr : Int) (text cells M : List Int) (h : Int) : Exit → Prop := fun e =>
  match e with
  | .ret (some v) σ => v = (Ip6Model.ip6Aton text cells).1 ∧ ∃ contents, σ.glob = withMemory γ contents ∧
      AgreeBelow contents (writeBlock M addr (Ip6Model.ip6Aton text cells).2) h
  | _ => False

theorem AEnv.cells_len {γ cp addr text cells M h} (E : AEnv γ cp addr text cells M h) : cells.length = 4 := by
  rw [← E.hcells]; have := E.hah; have := E.hroom; have := E.ha1; simp; omega

theorem AEnv.tchar {γ cp addr text cells M h} (E : AEnv γ cp addr text cells M h) (k : Nat)
    (hk : k ≤ text.length) : M[(cp + k).toNat]?.getD 0 = (text.drop k).headD 0 := by
  have := E.hcph; have := E.hroom; have := E.hcp
  have h1 := textAt_cells M cp E.hcp (by rw [E.htext]; omega) k (by rw [E.htext]; exact hk)
  rw [E.htext] at h1; exact h1

theorem AEnv.text_nz {γ cp addr text cells M h} (E : AEnv γ cp addr text cells M h) :
    ∀ x ∈ text, x ≠ 0 := by
  rw [← E.htext]; exact textAt_nz M cp

theorem headD_drop_ne {text : List Int} (hnz : ∀ x ∈ text, x ≠ 0) (k : Nat) (hk : k ≤ text.length) :
    (text.drop k).headD 0 ≠ 0 ↔ k < text.length := by
  constructor
  · intro h
    exact Classical.byContradiction fun h' => h (by rw [List.drop_of_length_le (by omega)]; rfl)
  · intro h
    rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem h]
    exact hnz _ (List.getElem_mem h)

theorem drop_cons_headD {text : List Int} {k : Nat} (hk : k < text.length) :
    text.drop k = (text.drop k).headD 0 :: text.drop (k + 1) := by
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.drop_eq_getElem_cons hk

/-- Memory during the parse agrees with the model's cells below `heap_top`. -/
theorem agree_read {M C cs : List Int} {addr h : Int} (hag : AgreeBelow C (writeBlock M addr cs) h)
    (hcs : cs.length = 4) (ha : 0 ≤ addr) (hfit : addr + 4 ≤ M.length) (a : Nat) (hah : (a : Int) < h) :
    C[a]?.getD 0 = if addr.toNat ≤ a ∧ a < addr.toNat + 4 then cs[a - addr.toNat]?.getD 0 else M[a]?.getD 0 := by
  have h1 := hag.2 a hah
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at h1
  rw [h1, getD_writeBlock (by omega), hcs]

theorem agree_len {M C cs : List Int} {addr h : Int} (hag : AgreeBelow C (writeBlock M addr cs) h)
    (hcs : cs.length = 4) (ha : 0 ≤ addr) (hfit : addr + 4 ≤ M.length) : C.length = M.length := by
  rw [hag.1, writeBlock_length (by omega)]

theorem AEnv.cread {γ cp addr text cells M h} (E : AEnv γ cp addr text cells M h) {C cs : List Int}
    (hag : AgreeBelow C (writeBlock M addr cs) h) (hcs : cs.length = 4) (k : Nat) (hk : k ≤ text.length) :
    C[(cp + k).toNat]?.getD 0 = (text.drop k).headD 0 := by
  have := E.hcph; have := E.hroom; have := E.hcp; have := E.hdis; have := E.ha1; have := E.hah
  rw [agree_read hag hcs (by omega) (by omega) _ (by omega), ifNeg (by omega), E.tchar k hk]

theorem AEnv.wread {γ cp addr text cells M h} (E : AEnv γ cp addr text cells M h) {C cs : List Int}
    (hag : AgreeBelow C (writeBlock M addr cs) h) (hcs : cs.length = 4) (i : Nat) (hi : i < 4) :
    C[(addr + i).toNat]?.getD 0 = cs.getD i 0 := by
  have := E.hroom; have := E.ha1; have := E.hah
  rw [agree_read hag hcs (by omega) (by omega) _ (by omega), ifPos (by omega),
    List.getD_eq_getElem?_getD]
  congr 2; omega

theorem agree_store {M C cs : List Int} {addr h : Int} (hag : AgreeBelow C (writeBlock M addr cs) h)
    (hcs : cs.length = 4) (ha : 0 ≤ addr) (hfit : addr + 4 ≤ M.length) (i : Nat) (hi : i < 4) (v : Int) :
    AgreeBelow (C.set (addr + i).toNat v) (writeBlock M addr (cs.set i v)) h := by
  have hCl := agree_len hag hcs ha hfit
  refine ⟨by rw [List.length_set, hCl, writeBlock_length (by simp; omega)], fun a hah => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Lib.getD_set,
    getD_writeBlock (by simp; omega), List.length_set, hcs, agree_read hag hcs ha hfit a hah, Lib.getD_set, hcs]
  by_cases e : (addr + i).toNat = a
  · rw [ifPos ⟨e, by omega⟩, ifPos (by omega), ifPos ⟨by omega, by omega⟩]
  · rw [ifNeg (fun h => e h.1)]
    split
    · rw [ifNeg (fun h => e (by omega))]
    · rfl

theorem wb_region {M : List Int} {addr : Int} (ha : 0 ≤ addr) (hfit : addr + 4 ≤ M.length) :
    writeBlock M addr ((M.drop addr.toNat).take 4) = M := by
  have hl : ((M.drop addr.toNat).take 4).length = 4 := by simp; omega
  apply Lib.ext_getD
  · rw [writeBlock_length (by omega)]
  · intro a _
    rw [getD_writeBlock (by omega), hl]
    split
    · rw [Lib.getD_take, ifPos (by omega), Lib.getD_drop]; congr 2; omega
    · rfl

theorem agree_refl (C : List Int) (h : Int) : AgreeBelow C C h := ⟨rfl, fun _ _ => rfl⟩

theorem withMemory_self {γ : GlobalState} {M : List Int} (h : γ.arrs "mem" = M) : withMemory γ M = γ := by
  simp only [withMemory, Globals.putArr, upd_self_of h]

theorem aq_none {γ : GlobalState} {cp addr : Int} {text cells M : List Int} {h : Int}
    (E : AEnv γ cp addr text cells M h) (hn : Ip6Model.countColons 8 text = none) (τ : State)
    (hg : τ.glob = γ) : AQ γ addr text cells M h (.ret (some 0) τ) := by
  have hA : Ip6Model.ip6Aton text cells = (0, cells) := by simp [Ip6Model.ip6Aton, hn]
  refine ⟨by rw [hA], M, by rw [hg, withMemory_self E.hM], ?_⟩
  rw [hA, ← E.hcells, wb_region (by have := E.ha1; omega) (by have := E.hah; have := E.hroom; omega)]
  exact agree_refl M h

theorem xg (x : Int) : (if (if (if x ≥ 48 then decide (x ≤ 57) else false) = true then true
      else if x ≥ 97 then decide (x ≤ 102) else false) = true then true
    else if x ≥ 65 then decide (x ≤ 70) else false) = true ↔
    ((48 ≤ x ∧ x ≤ 57 ∨ 97 ≤ x ∧ x ≤ 102) ∨ 65 ≤ x ∧ x ≤ 70) := by
  by_cases h1 : x ≥ 48 <;> by_cases h2 : x ≤ 57 <;> by_cases h3 : x ≥ 97 <;> by_cases h4 : x ≤ 102 <;>
    by_cases h5 : x ≥ 65 <;> by_cases h6 : x ≤ 70 <;> simp [h1, h2, h3, h4, h5, h6] <;> omega

def CPost (γ : GlobalState) (text : List Int) (σ τ : State) : Prop :=
  τ.glob = γ ∧ (∀ y, y ≠ "zero_blocks" → y ≠ "s" → y ≠ "go" → y ≠ "check_ipv4_mapped" → τ.loc y = σ.loc y) ∧
  0 ≤ τ.loc "zero_blocks" ∧ τ.loc "zero_blocks" < 4294967296 ∧
  Ip6Model.countColons 8 text = some (τ.loc "zero_blocks", τ.loc "check_ipv4_mapped")

def CInv (γ : GlobalState) (cp : Int) (text : List Int) (σ τ : State) : Prop :=
  τ.glob = γ ∧ (∀ y, y ≠ "zero_blocks" → y ≠ "s" → y ≠ "go" → y ≠ "check_ipv4_mapped" → τ.loc y = σ.loc y) ∧
  ∃ k : Nat, k ≤ text.length ∧ τ.loc "s" = cp + k ∧ 0 ≤ τ.loc "zero_blocks" ∧ τ.loc "zero_blocks" < 4294967296 ∧
    ((τ.loc "go" = 1 ∧ τ.loc "check_ipv4_mapped" = 0 ∧
        Ip6Model.countColons (τ.loc "zero_blocks") (text.drop k) = Ip6Model.countColons 8 text) ∨
     (τ.loc "go" = 0 ∧ Ip6Model.countColons 8 text = some (τ.loc "zero_blocks", τ.loc "check_ipv4_mapped")))

theorem count_loop {γ : GlobalState} {cp addr : Int} {text cells M : List Int} {h : Int}
    (E : AEnv γ cp addr text cells M h) (σ : State) (hg : σ.glob = γ) (hs : σ.loc "s" = cp)
    (hgo : σ.loc "go" = 1) (hzb : σ.loc "zero_blocks" = 8) (hck : σ.loc "check_ipv4_mapped" = 0) :
    WpD TL GL (WHILE (V "go" ==? 1 &&? A "mem" (V "s") !=? 0) (
     IF (A "mem" (V "s") ==? 58) (
       "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1) (
       IF (A "mem" (V "s") ==? 46) (
         IF (V "zero_blocks" ==? 5 ||? V "zero_blocks" ==? 2) (
           "check_ipv4_mapped" ::= 1 ;;
           "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1) (
           RETURN 0) ;;
         "go" ::= 0) (
         WHEN (!? (BV.cast 8 (A "mem" (V "s")) >=? 48 &&? BV.cast 8 (A "mem" (V "s")) <=? 57 ||? BV.cast 8 (A "mem" (V "s")) >=? 97 &&? BV.cast 8 (A "mem" (V "s")) <=? 102 ||? BV.cast 8 (A "mem" (V "s")) >=? 65 &&? BV.cast 8 (A "mem" (V "s")) <=? 70)) (
           "go" ::= 0))) ;;
     WHEN (V "go" ==? 1) ("s" ::= V "s" + 1)))
      (onOk (CPost γ text σ) (AQ γ addr text cells M h)) σ := by
  have hnz := E.text_nz
  have hcpl := E.hcph; have := E.hroom; have := E.hcp
  have hML : (γ.arrs "mem").length = M.length := by rw [E.hM]
  wp_while (fun τ => CInv γ cp text σ τ)
  case init =>
    refine ⟨hg, fun _ _ _ _ _ => rfl, 0, by omega, by simp [hs], by omega, by omega, Or.inl ⟨hgo, hck, ?_⟩⟩
    rw [hzb]; rfl
  case guard =>
    rintro τ ⟨hg', -, k, hk, hs', -⟩
    have hrd := E.tchar k hk
    refine ⟨if τ.loc "go" = 1 then !decide ((text.drop k).headD 0 = 0) else false, ?_⟩
    wp_eval [hg', hs', E.hM, hrd]
    rw [ifPos (show 0 ≤ cp + (k : Int) ∧ (cp + (k : Int)).toNat < M.length by omega)]
    split <;> rfl
  case body =>
    rintro τ ⟨hg', hloc, k, hk, hs', hz0, hz1, ⟨hgo', hck', hcc⟩ | ⟨hgo', -⟩⟩ hgd
    · have hrd := E.tchar k hk
      have hb : 0 ≤ cp + (k : Int) ∧ (cp + (k : Int)).toNat < M.length := by omega
      wp_eval [hg', hs', E.hM, hrd, hgo', hb] at hgd
      have hkl : k < text.length := (headD_drop_ne hnz k hk).1 hgd
      have hdc := drop_cons_headD hkl
      generalize hc : (text.drop k).headD 0 = c at *
      rw [hdc] at hcc
      have hz := hz0; have hz' := hz1
      generalize hZ : τ.loc "zero_blocks" = zb at *
      have hsub : BV.binaryTotal 32 .sub zb 1 = (zb - 1) % 4294967296 := bt_sub 32 zb 1
      by_cases h58 : c = 58
      · refine WpD.ite_true_seq (by wp_eval [hg', hs', E.hM, hrd, hb, h58]) ?_
        refine WpD.lassign_seq (v := BV.binaryTotal 32 .sub zb 1) (by wp_eval [hZ, hsub]) ?_
        refine WpD.ite_true (by wp_eval [hgo']) ?_
        refine WpD.lassign (v := cp + ((k + 1 : Nat) : Int)) (by wp_eval [hs']; omega) ?_
        refine ⟨hg', fun y h1 h2 h3 h4 => by simp [State.updLocal, upd, h1, h2, hloc y h1 h2 h3 h4],
          k + 1, by omega, by simp [State.updLocal, upd], by simp [State.updLocal, upd, hsub]; omega,
          by simp [State.updLocal, upd, hsub]; omega, Or.inl ⟨by simp [State.updLocal, upd, hgo'],
          by simp [State.updLocal, upd, hck'], ?_⟩⟩
        simp only [State.updLocal, upd, ite_true, show ("zero_blocks" : Var) ≠ "s" by decide, if_false]
        rw [← hcc]; simp [Ip6Model.countColons, h58]
      · refine WpD.ite_false_seq (by wp_eval [hg', hs', E.hM, hrd, hb]; exact h58) ?_
        by_cases h46 : c = 46
        · refine WpD.ite_true_seq (by wp_eval [hg', hs', E.hM, hrd, hb, h46]) ?_
          refine WpD.seq_assoc ?_
          by_cases h52 : zb = 5 ∨ zb = 2
          · refine WpD.ite_true_seq (by wp_eval [hZ]; omega) ?_
            refine WpD.seq_assoc ?_
            refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
            refine WpD.lassign_seq (v := BV.binaryTotal 32 .sub zb 1) (by wp_eval [hZ, hsub]) ?_
            refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
            refine WpD.ite_false (by wp_eval) ?_
            refine WpD.skip ⟨hg', fun y h1 h2 h3 h4 => by simp [State.updLocal, upd, h1, h2, h3, h4, hloc y h1 h2 h3 h4],
              k, hk, by simp [State.updLocal, upd, hs'], by simp [State.updLocal, upd, hsub]; omega,
              by simp [State.updLocal, upd, hsub]; omega, Or.inr ⟨by simp [State.updLocal, upd], ?_⟩⟩
            simp only [State.updLocal, upd, ite_true, show ("zero_blocks" : Var) ≠ "go" by decide,
              show ("check_ipv4_mapped" : Var) ≠ "go" by decide,
              show ("check_ipv4_mapped" : Var) ≠ "zero_blocks" by decide, if_false]
            rw [← hcc]; simp [Ip6Model.countColons, h58, h46, h52]
          · refine WpD.ite_false_seq (by wp_eval [hZ]; omega) ?_
            refine retv_seq (v := 0) (by wp_eval) ?_
            refine aq_none E ?_ τ hg'
            rw [← hcc]; simp [Ip6Model.countColons, h58, h46, h52]
        · refine WpD.ite_false_seq (by wp_eval [hg', hs', E.hM, hrd, hb]; exact h46) ?_
          by_cases hx : isXDigitB c = true
          · have hx' := hx
            simp only [isXDigitB, isDigitB, inRangeB, norm_eq, Bool.and_eq_true, Bool.or_eq_true,
              decide_eq_true_eq, Int.reducePow] at hx'
            refine WpD.ite_false_seq (by wp_eval [hg', hs', E.hM, hrd, hb]; exact (xg _).2 hx') ?_
            refine WpD.skip_seq ?_
            refine WpD.ite_true (by wp_eval [hgo']) ?_
            refine WpD.lassign (v := cp + ((k + 1 : Nat) : Int)) (by wp_eval [hs']; omega) ?_
            refine ⟨hg', fun y h1 h2 h3 h4 => by simp [State.updLocal, upd, h2, hloc y h1 h2 h3 h4],
              k + 1, by omega, by simp [State.updLocal, upd], by simp [State.updLocal, upd, hZ]; omega,
              by simp [State.updLocal, upd, hZ]; omega, Or.inl ⟨by simp [State.updLocal, upd, hgo'],
              by simp [State.updLocal, upd, hck'], ?_⟩⟩
            simp only [State.updLocal, upd, show ("zero_blocks" : Var) ≠ "s" by decide, if_false, hZ]
            rw [← hcc]; simp [Ip6Model.countColons, h58, h46, hx]
          · have hx' := hx
            simp only [isXDigitB, isDigitB, inRangeB, norm_eq, Bool.and_eq_true, Bool.or_eq_true,
              decide_eq_true_eq, Int.reducePow] at hx'
            refine WpD.ite_true_seq (by wp_eval [hg', hs', E.hM, hrd, hb]; guard_omega) ?_
            refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
            refine WpD.ite_false (by wp_eval) ?_
            refine WpD.skip ⟨hg', fun y h1 h2 h3 h4 => by simp [State.updLocal, upd, h3, hloc y h1 h2 h3 h4],
              k, hk, by simp [State.updLocal, upd, hs'], by simp [State.updLocal, upd, hZ]; omega,
              by simp [State.updLocal, upd, hZ]; omega, Or.inr ⟨by simp [State.updLocal, upd], ?_⟩⟩
            simp only [State.updLocal, upd, show ("zero_blocks" : Var) ≠ "go" by decide,
              show ("check_ipv4_mapped" : Var) ≠ "go" by decide, if_false, hZ, hck']
            rw [← hcc]; simp [Ip6Model.countColons, h58, h46, hx]
    · wp_eval [hgo'] at hgd
  case exit =>
    rintro τ ⟨hg', hloc, k, hk, hs', hz0, hz1, ⟨hgo', hck', hcc⟩ | ⟨hgo', hcc⟩⟩ hgd
    · have hrd := E.tchar k hk
      have hb : 0 ≤ cp + (k : Int) ∧ (cp + (k : Int)).toNat < M.length := by omega
      wp_eval [hg', hs', E.hM, hrd, hgo', hb] at hgd
      have hkl : k = text.length := Classical.byContradiction fun hne =>
        (headD_drop_ne hnz k hk).2 (by omega) hgd
      subst hkl
      refine ⟨hg', hloc, hz0, hz1, ?_⟩
      rw [← hcc, List.drop_length, hck']; rfl
    · exact ⟨hg', hloc, hz0, hz1, hcc⟩

theorem agree_trans {X Y Z : List Int} {h : Int} (h1 : AgreeBelow X Y (h + 1)) (h2 : AgreeBelow Y Z h) :
    AgreeBelow X Z h :=
  ⟨h1.1.trans h2.1, fun a ha => (h1.2 a (by omega)).trans (h2.2 a ha)⟩

theorem store_block {γ : GlobalState} {cp addr : Int} {text cells M : List Int} {h : Int}
    (E : AEnv γ cp addr text cells M h) {rest : Cmd} {Q : Exit → Prop} (τ : State) (st : Ip6Model.AtonSt)
    (C : List Int) (hai : τ.loc "addr_index" = st.addrIndex) (hcbi : τ.loc "current_block_index" = st.cbi)
    (hcbv : τ.loc "current_block_value" = st.cbv) (ha : τ.loc "addr" = addr) (hcl : st.cells.length = 4)
    (hc0 : 0 ≤ st.cbi) (hc7 : st.cbi ≤ 7) (hai2 : st.addrIndex = st.cbi / 2)
    (hA : τ.glob.arrs = upd γ.arrs "mem" C) (hag : AgreeBelow C (writeBlock M addr st.cells) h)
    (k : ∀ (τ' : State) (C' : List Int), τ'.glob.vars = τ.glob.vars → τ'.glob.arrs = upd γ.arrs "mem" C' →
      AgreeBelow C' (writeBlock M addr (Ip6Model.storeBlock st).cells) h →
      τ'.loc "addr_index" = (Ip6Model.storeBlock st).addrIndex →
      (∀ y, y ≠ "addr_index" → τ'.loc y = τ.loc y) → WpD TL GL rest Q τ') :
    WpD TL GL (IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
        "mem"⟦V "addr" + V "addr_index"⟧ ::= BV.bor 32 (A "mem" (V "addr" + V "addr_index")) (V "current_block_value") ;;
        "addr_index" ::= BV.add 32 (V "addr_index") 1) (
        "mem"⟦V "addr" + V "addr_index"⟧ ::= BV.shl 32 (V "current_block_value") 16) ;; rest) Q τ := by
  have hm : τ.glob.arrs "mem" = C := by rw [hA]; simp [upd]
  have := E.ha1; have := E.hah; have := E.hroom
  have hCl := agree_len hag hcl (by omega) (by omega)
  obtain ⟨i, hi⟩ : ∃ i : Nat, st.addrIndex = i := ⟨st.addrIndex.toNat, by omega⟩
  have hi4 : i < 4 := by omega
  have hrd := E.wread hag hcl i hi4
  have hand : BV.binaryTotal 32 .and st.cbi 1 = st.cbi % 2 := by rw [bt_and]; exact band_1 _
  by_cases hodd : st.cbi % 2 = 1
  · have hst : Ip6Model.storeBlock st = { st with
        cells := st.cells.set i (BV.binaryTotal 32 .or (st.cells.getD i 0) st.cbv)
        addrIndex := i + 1 } := by
      simp only [Ip6Model.storeBlock, hand, hodd, hi]; simp [bt_add]; omega
    refine WpD.ite_true_seq (by wp_eval [hcbi, band_1]; omega) ?_
    refine WpD.seq_assoc ?_
    refine WpD.store_seq (v := BV.binaryTotal 32 .or (st.cells.getD i 0) st.cbv) (by wp_value [ha, hai, hi])
      (by wp_eval [ha, hai, hi, hm, hrd, hcbv, bt_or]; omega) (by omega) (by wp_eval [hm, hCl]; omega) ?_
    refine WpD.lassign_seq (v := i + 1) (by wp_eval [hai, hi]; omega) ?_
    refine k _ (C.set (addr + i).toNat (BV.binaryTotal 32 .or (st.cells.getD i 0) st.cbv)) rfl
      (by simp [State.updLocal, State.updArr, hA, hm, Lib.upd_upd_same])
      (by rw [hst]; exact agree_store hag hcl (by omega) (by omega) i hi4 _)
      (by simp [State.updLocal, upd, hst]) (fun y hy => by simp [State.updLocal, State.updArr, upd, hy])
  · have hst : Ip6Model.storeBlock st = { st with
        cells := st.cells.set i (BV.binaryTotal 32 .shl st.cbv 16) } := by
      simp only [Ip6Model.storeBlock, hand, hi]; simp; omega
    refine WpD.ite_false_seq (by wp_eval [hcbi, band_1]; omega) ?_
    refine WpD.store_seq (v := BV.binaryTotal 32 .shl st.cbv 16) (by wp_value [ha, hai, hi])
      (by wp_eval [hcbv, bt_shl]) (by omega) (by wp_eval [hm, hCl]; omega) ?_
    refine k _ (C.set (addr + i).toNat (BV.binaryTotal 32 .shl st.cbv 16)) rfl
      (by simp [State.updArr, hA, hm, Lib.upd_upd_same])
      (by rw [hst]; exact agree_store hag hcl (by omega) (by omega) i hi4 _)
      (by simp [State.updArr, hai, hst, hi]) (fun y hy => by simp [State.updArr])

/-- The scalars of a model state, its shape, and memory agreeing with its cells. -/
def AtS (γ : GlobalState) (addr : Int) (M : List Int) (h : Int) (τ : State) (st : Ip6Model.AtonSt) : Prop :=
  τ.loc "addr_index" = st.addrIndex ∧ τ.loc "current_block_index" = st.cbi ∧
  τ.loc "current_block_value" = st.cbv ∧ τ.loc "zero_blocks" = st.zeroBlocks ∧
  st.cells.length = 4 ∧ 0 ≤ st.cbi ∧ st.cbi ≤ 7 ∧ st.addrIndex = st.cbi / 2 ∧
  0 ≤ st.cbv ∧ st.cbv < 4294967296 ∧ 0 ≤ st.zeroBlocks ∧ st.zeroBlocks < 4294967296 ∧
  τ.glob.vars = γ.vars ∧ ∃ C, τ.glob.arrs = upd γ.arrs "mem" C ∧ AgreeBelow C (writeBlock M addr st.cells) h

theorem zero_loop {γ : GlobalState} {cp addr : Int} {text cells M : List Int} {h : Int}
    (E : AEnv γ cp addr text cells M h) {Q : Exit → Prop} (σ : State) (st3 : Ip6Model.AtonSt)
    (hS : AtS γ addr M h σ st3) (ha : σ.loc "addr" = addr)
    (hret : ∀ (cs : List Int) (τ : State) (C : List Int), Ip6Model.zeroRun st3.zeroBlocks.toNat st3 = .error cs →
      τ.glob.vars = γ.vars → τ.glob.arrs = upd γ.arrs "mem" C → AgreeBelow C (writeBlock M addr cs) h →
      Q (.ret (some 0) τ)) :
    WpD TL GL (WHILE (BV.ult 32 0 (V "zero_blocks")) (
            "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1 ;;
            IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
              "addr_index" ::= BV.add 32 (V "addr_index") 1) (
              WHEN (V "addr" !=? 0) ("mem"⟦V "addr" + V "addr_index"⟧ ::= 0)) ;;
            "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
            WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0)))
      (onOk (fun τ => ∃ st4, Ip6Model.zeroRun st3.zeroBlocks.toNat st3 = .ok st4 ∧ AtS γ addr M h τ st4 ∧
        ∀ y, y ≠ "zero_blocks" → y ≠ "addr_index" → y ≠ "current_block_index" → τ.loc y = σ.loc y) Q) σ := by
  have := E.ha1; have := E.hah; have := E.hroom
  wp_while (fun τ => ∃ (n : Nat) (st' : Ip6Model.AtonSt),
    Ip6Model.zeroRun n st' = Ip6Model.zeroRun st3.zeroBlocks.toNat st3 ∧ st'.zeroBlocks = n ∧
    AtS γ addr M h τ st' ∧ st'.cbv = st3.cbv ∧
    ∀ y, y ≠ "zero_blocks" → y ≠ "addr_index" → y ≠ "current_block_index" → τ.loc y = σ.loc y)
  case init =>
    exact ⟨st3.zeroBlocks.toNat, st3, rfl, by have := hS.2.2.2.2.2.2.2.2.2.2.1; omega, hS, rfl,
      fun _ _ _ _ => rfl⟩
  case guard => intro τ _; exact ⟨_, by wp_eval; rfl⟩
  case body =>
    rintro τ ⟨n, st', hrun, hzn, ⟨hai, hcbi, hcbv, hzb, hcl, hc0, hc7, hai2, hv0, hv1, hz0, hz1, hV, C, hA, hag⟩,
      hcv, hloc⟩ hg
    have hn0 : n ≠ 0 := by wp_eval [hzb, hzn] at hg; omega
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hm : τ.glob.arrs "mem" = C := by rw [hA]; simp [upd]
    have hCl := agree_len hag hcl (by omega) (by omega)
    have haτ : τ.loc "addr" = addr := by rw [hloc _ (by decide) (by decide) (by decide), ha]
    obtain ⟨i, hi⟩ : ∃ i : Nat, st'.addrIndex = i := ⟨st'.addrIndex.toNat, by omega⟩
    have hand : BV.binaryTotal 32 .and st'.cbi 1 = st'.cbi % 2 := by rw [bt_and]; exact band_1 _
    refine WpD.lassign_seq (v := n) (by wp_eval [hzb, hzn]; omega) ?_
    -- the model's step
    generalize hst1 : (if BV.binaryTotal 32 .and st'.cbi 1 ≠ 0 then
        { st' with addrIndex := BV.binaryTotal 32 .add st'.addrIndex 1 }
      else { st' with cells := st'.cells.set st'.addrIndex.toNat 0 }) = st1
    have hrun' : Ip6Model.zeroRun (n + 1) st' =
        (if BV.relation 32 .ult 7 (BV.binaryTotal 32 .add st1.cbi 1) = true then .error st1.cells
         else Ip6Model.zeroRun n { st1 with cbi := (BV.binaryTotal 32 .add st1.cbi 1), zeroBlocks := (BV.binaryTotal 32 .sub st'.zeroBlocks 1) }) := by
      rw [← hst1]; rfl
    -- run the body up to the index step, landing in a state for `st1`
    have step : ∀ τ1 : State, τ1.loc "addr_index" = st1.addrIndex → τ1.loc "current_block_index" = st'.cbi →
        τ1.loc "current_block_value" = st'.cbv → τ1.loc "zero_blocks" = n → τ1.glob.vars = γ.vars →
        (∃ C1, τ1.glob.arrs = upd γ.arrs "mem" C1 ∧ AgreeBelow C1 (writeBlock M addr st1.cells) h) →
        (∀ y, y ≠ "zero_blocks" → y ≠ "addr_index" → y ≠ "current_block_index" → τ1.loc y = σ.loc y) →
        st1.cells.length = 4 → st1.cbi = st'.cbi → st1.zeroBlocks = st'.zeroBlocks → st1.cbv = st'.cbv →
        (st'.cbi % 2 = 1 → st1.addrIndex = st'.addrIndex + 1) → (st'.cbi % 2 = 0 → st1.addrIndex = st'.addrIndex) →
        WpD TL GL ("current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
          WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0))
          (onOk (fun τ => ∃ (n : Nat) (st' : Ip6Model.AtonSt),
            Ip6Model.zeroRun n st' = Ip6Model.zeroRun st3.zeroBlocks.toNat st3 ∧ st'.zeroBlocks = n ∧
            AtS γ addr M h τ st' ∧ st'.cbv = st3.cbv ∧
            ∀ y, y ≠ "zero_blocks" → y ≠ "addr_index" → y ≠ "current_block_index" → τ.loc y = σ.loc y) Q) τ1 := by
      intro τ1 e1 e2 e3 e4 e5 ⟨C1, e6, e7⟩ e8 e9 e10 e11 e12 e13 e14
      refine WpD.lassign_seq (v := st'.cbi + 1) (by wp_eval [e2]; omega) ?_
      have hbt : BV.binaryTotal 32 .add st1.cbi 1 = st'.cbi + 1 := by rw [bt_add, e10]; omega
      by_cases h7 : st'.cbi = 7
      · refine WpD.ite_true (by wp_eval; omega) ?_
        refine WpD.retv (v := 0) (by wp_eval) ?_
        refine hret _ _ C1 ?_ (by simp [State.updLocal, e5]) (by simp [State.updLocal, e6]) e7
        rw [← hrun, hrun']
        simp only [hbt, rel_ult]; rw [ifPos (by simp; omega)]
      · refine WpD.ite_false (by wp_eval; omega) ?_
        refine WpD.skip ⟨n, { st1 with cbi := (BV.binaryTotal 32 .add st1.cbi 1), zeroBlocks := (BV.binaryTotal 32 .sub st'.zeroBlocks 1) }, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hrun, hrun']; simp only [hbt, rel_ult]; rw [ifNeg (by simp; omega)]
        · simp only [bt_sub]; omega
        · refine ⟨by simp [State.updLocal, upd, e1], by simp [State.updLocal, upd, hbt],
            by simp [State.updLocal, upd, e3, e12], by simp [State.updLocal, upd, e4, bt_sub]; omega,
            e9, by simp only [hbt]; omega, by simp only [hbt]; omega, ?_, by simp only [e12]; omega,
            by simp only [e12]; omega, by simp [bt_sub]; omega, by simp [bt_sub]; omega,
            by simp [State.updLocal, e5], C1, by simp [State.updLocal, e6], e7⟩
          simp only [hbt]
          by_cases hodd : st'.cbi % 2 = 1
          · rw [e13 hodd]; omega
          · rw [e14 (by omega)]; omega
        · simp [e12, hcv]
        · intro y h1 h2 h3; simp [State.updLocal, upd, h3, e8 y h1 h2 h3]
    by_cases hodd : st'.cbi % 2 = 1
    · have e1 : st1 = { st' with addrIndex := i + 1 } := by
        rw [← hst1, hand, ifPos (by omega), hi, bt_add]; congr 1; omega
      refine WpD.ite_true_seq (by wp_eval [hcbi, band_1]; omega) ?_
      refine WpD.lassign_seq (v := i + 1) (by wp_eval [hai, hi]; omega) ?_
      refine step _ (by simp [State.updLocal, upd, e1]) (by simp [State.updLocal, upd, hcbi])
        (by simp [State.updLocal, upd, hcbv]) (by simp [State.updLocal, upd]) (by simp [State.updLocal, hV])
        ⟨C, by simp [State.updLocal, hA], by rw [e1]; exact hag⟩
        (fun y h1 h2 h3 => by simp [State.updLocal, upd, h1, h2, hloc y h1 h2 h3])
        (by rw [e1]; exact hcl) (by rw [e1]) (by rw [e1]) (by rw [e1]) (fun _ => by rw [e1, hi])
        (fun h => by omega)
    · have e1 : st1 = { st' with cells := st'.cells.set i 0 } := by
        rw [← hst1, hand, ifNeg (by omega), hi]; rfl
      refine WpD.ite_false_seq (by wp_eval [hcbi, band_1]; omega) ?_
      refine WpD.ite_true_seq (by wp_eval [haτ]; omega) ?_
      refine WpD.store_seq (v := 0) (by wp_value [haτ, hai, hi]) (by wp_eval) (by omega)
        (by wp_eval [hm, hCl]; omega) ?_
      refine step _ (by simp [State.updArr, State.updLocal, upd, e1, hai]) (by simp [State.updArr, State.updLocal, upd, hcbi])
        (by simp [State.updArr, State.updLocal, upd, hcbv]) (by simp [State.updArr, State.updLocal, upd])
        (by simp [State.updArr, State.updLocal, hV])
        ⟨C.set (addr + i).toNat 0, by simp [State.updArr, State.updLocal, hA, hm, Lib.upd_upd_same],
          by rw [e1]; exact agree_store hag hcl (by omega) (by omega) i (by omega) 0⟩
        (fun y h1 h2 h3 => by simp [State.updArr, State.updLocal, upd, h1, hloc y h1 h2 h3])
        (by rw [e1]; simp [hcl]) (by rw [e1]) (by rw [e1]) (by rw [e1]) (fun h => by omega)
        (fun _ => by rw [e1])
  case exit =>
    rintro τ ⟨n, st', hrun, hzn, hS', hcv, hloc⟩ hg
    have hz1 := hS'.2.2.2.2.2.2.2.2.2.2.2.1
    have hn0 : n = 0 := by wp_eval [hS'.2.2.2.1, hzn] at hg; omega
    subst hn0
    exact ⟨st', by rw [← hrun]; rfl, hS', hloc⟩

theorem glob_eq {τ : State} {γ : GlobalState} {C : List Int} (hV : τ.glob.vars = γ.vars)
    (hA : τ.glob.arrs = upd γ.arrs "mem" C) : τ.glob = withMemory γ C := by
  obtain ⟨⟨v, a⟩, l⟩ := τ
  simp only at hV hA
  simp [withMemory, Globals.putArr, hV, hA]

def startSt (zb : Int) (cells : List Int) : Ip6Model.AtonSt := ⟨0, 0, 0, zb, cells⟩

theorem aq_ret0 {γ : GlobalState} {addr : Int} {text cells M : List Int} {h zb check : Int}
    (hcnt : Ip6Model.countColons 8 text = some (zb, check)) {cs : List Int}
    (hp : Ip6Model.parse check (startSt zb cells) text = .ret0 cs) (τ : State) (C : List Int)
    (hV : τ.glob.vars = γ.vars) (hA : τ.glob.arrs = upd γ.arrs "mem" C)
    (hag : AgreeBelow C (writeBlock M addr cs) h) : AQ γ addr text cells M h (.ret (some 0) τ) := by
  have hA' : Ip6Model.ip6Aton text cells = (0, cs) := by
    simp only [Ip6Model.ip6Aton, hcnt]; rw [show (⟨0, 0, 0, zb, cells⟩ : Ip6Model.AtonSt) = startSt zb cells from rfl, hp]
  exact ⟨by rw [hA'], C, glob_eq hV hA, by rw [hA']; exact hag⟩

def PInv (γ : GlobalState) (cp addr : Int) (text cells M : List Int) (h zb check : Int) (τ : State) : Prop :=
  τ.loc "addr" = addr ∧ τ.loc "check_ipv4_mapped" = check ∧
  ((τ.loc "brk" = 0 ∧ τ.loc "jumped" = 0 ∧ ∃ (st : Ip6Model.AtonSt) (k : Nat), k ≤ text.length ∧
      τ.loc "s" = cp + k ∧ AtS γ addr M h τ st ∧
      Ip6Model.parse check st (text.drop k) = Ip6Model.parse check (startSt zb cells) text) ∨
   (τ.loc "brk" = 1 ∧ ∃ (st : Ip6Model.AtonSt) (jumped : Bool),
      Ip6Model.parse check (startSt zb cells) text = .done st jumped ∧
      τ.loc "jumped" = (if jumped then 1 else 0) ∧ AtS γ addr M h τ st))

def colonTail (check : Int) (st2 : Ip6Model.AtonSt) : List Int → Ip6Model.ParseEnd
  | [] => Ip6Model.parse check { st2 with cbv := 0 } []
  | c2 :: rest2 =>
      if c2 = 58 then
        if rest2.headD 0 = 58 then .ret0 st2.cells
        else match Ip6Model.zeroRun (BV.norm 32 st2.zeroBlocks).toNat { st2 with cbv := 0 } with
          | .error cells => .ret0 cells
          | .ok st4 => Ip6Model.parse check st4 rest2
      else Ip6Model.parse check { st2 with cbv := 0 } (c2 :: rest2)

theorem parse_colon_none {check : Int} {st : Ip6Model.AtonSt} {rest : List Int}
    (hmn : ¬ (check ≠ 0 ∧ (Ip6Model.afterColon st).cbi = 6 ∧ (Ip4Model.ip4Aton rest).isSome)) :
    Ip6Model.parse check st (58 :: rest) =
      (if BV.relation 32 .ult 7 (Ip6Model.afterColon st).cbi = true then
        .ret0 (Ip6Model.afterColon st).cells
      else colonTail check (Ip6Model.afterColon st) rest) := by
  have hm : (if check ≠ 0 ∧ (Ip6Model.afterColon st).cbi = (6 : Int) then Ip4Model.ip4Aton rest else none) = none := by
    split
    · rename_i hc
      cases e : Ip4Model.ip4Aton rest with
      | none => rfl
      | some _ => exact absurd ⟨hc.1, hc.2, by simp [e]⟩ hmn
    · rfl
  conv => lhs; unfold Ip6Model.parse
  simp only [ite_true, hm]
  split
  · rfl
  · cases rest with
    | nil => rfl
    | cons c2 rest2 =>
      simp only [colonTail]
      split
      · split
        · rfl
        · rfl
      · rfl

theorem colon_rest {γ : GlobalState} {cp addr : Int} {text cells M : List Int} {h zb check : Int}
    (E : AEnv γ cp addr text cells M h) (hcnt : Ip6Model.countColons 8 text = some (zb, check))
    (τ : State) (st st2 : Ip6Model.AtonSt) (hst2 : Ip6Model.afterColon st = st2) (k : Nat) (C : List Int)
    (hV : τ.glob.vars = γ.vars) (hA : τ.glob.arrs = upd γ.arrs "mem" C)
    (hag : AgreeBelow C (writeBlock M addr st2.cells) h)
    (ha : τ.loc "addr" = addr) (hck : τ.loc "check_ipv4_mapped" = check) (hbrk : τ.loc "brk" = 0)
    (hjmp : τ.loc "jumped" = 0) (hs : τ.loc "s" = cp + k)
    (hai : τ.loc "addr_index" = st2.addrIndex)
    (hcbi : τ.loc "current_block_index" = st2.cbi)
    (hzb : τ.loc "zero_blocks" = st2.zeroBlocks)
    (hcl : st2.cells.length = 4) (hc1 : 1 ≤ st2.cbi)
    (hc8 : st2.cbi ≤ 8)
    (hai2 : st2.addrIndex = st2.cbi / 2)
    (hz0 : 0 ≤ st2.zeroBlocks) (hz1 : st2.zeroBlocks < 4294967296)
    (hk : k < text.length) (hdk : text.drop k = 58 :: text.drop (k + 1))
    (hpar : Ip6Model.parse check st (text.drop k) = Ip6Model.parse check (startSt zb cells) text)
    (hmn : ¬ (check ≠ 0 ∧ st2.cbi = 6 ∧ (Ip4Model.ip4Aton (text.drop (k + 1))).isSome)) :
    WpD TL GL (WHEN (V "brk" ==? 0) (
        "current_block_value" ::= BV.lit 32 0 ;;
        WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0) ;;
        WHEN (A "mem" (V "s" + 1) ==? 58) (
          WHEN (A "mem" (V "s" + 2) ==? 58) (RETURN 0) ;;
          "s" ::= V "s" + 1 ;;
          WHILE (BV.ult 32 0 (V "zero_blocks")) (
            "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1 ;;
            IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
              "addr_index" ::= BV.add 32 (V "addr_index") 1) (
              WHEN (V "addr" !=? 0) ("mem"⟦V "addr" + V "addr_index"⟧ ::= 0)) ;;
            "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
            WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0)))) ;;
      WHEN (V "brk" ==? 0) ("s" ::= V "s" + 1))
      (onOk (PInv γ cp addr text cells M h zb check) (AQ γ addr text cells M h)) τ := by
  have hP := parse_colon_none (st := st) (check := check) (rest := text.drop (k + 1)) (by rw [hst2]; exact hmn)
  rw [← hdk, hpar] at hP
  simp only [hst2] at hP
  have hnz := E.text_nz
  have := E.hcph; have := E.hcp; have := E.hroom
  have hm : τ.glob.arrs "mem" = C := by rw [hA]; simp [upd]
  have hCl := agree_len hag hcl (by have := E.ha1; omega) (by have := E.hah; omega)
  refine WpD.ite_true_seq (by wp_eval [hbrk]) ?_
  refine WpD.seq_assoc ?_
  refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
  refine WpD.seq_assoc ?_
  by_cases h8 : st2.cbi = 8
  · refine WpD.ite_true_seq (by wp_eval [hcbi, h8]) ?_
    refine retv_seq (v := 0) (by wp_eval) ?_
    refine aq_ret0 hcnt (cs := st2.cells) ?_ _ C (by simp [State.updLocal, hV]) (by simp [State.updLocal, hA]) hag
    rw [hP, rel_ult, ifPos (by simp [h8])]
  · refine WpD.ite_false_seq (by wp_eval [hcbi]; omega) ?_
    refine WpD.skip_seq ?_
    rw [rel_ult, ifNeg (by simp; omega)] at hP
    obtain ⟨st3, hst3⟩ : ∃ st3, ({ st2 with cbv := 0 } : Ip6Model.AtonSt) = st3 := ⟨_, rfl⟩
    have hS3 : ∀ τ' : State, τ'.loc "addr_index" = st2.addrIndex → τ'.loc "current_block_index" = st2.cbi →
        τ'.loc "current_block_value" = 0 → τ'.loc "zero_blocks" = st2.zeroBlocks → τ'.glob = τ.glob →
        AtS γ addr M h τ' st3 := by
      intro τ' e1 e2 e3 e4 e5
      rw [← hst3]
      exact ⟨e1, e2, e3, e4, hcl, by simp; omega, by simp; omega, hai2, by simp, by simp, hz0, hz1, by rw [e5, hV],
        C, by rw [e5, hA], hag⟩
    have hrd1 := E.cread hag hcl (k + 1) (by omega)
    have hb1 : 0 ≤ cp + ((k + 1 : Nat) : Int) ∧ (cp + ((k + 1 : Nat) : Int)).toNat < C.length := by omega
    generalize hc2 : (text.drop (k + 1)).headD 0 = c2 at hrd1
    by_cases h58 : c2 = 58
    · have hk1 : k + 1 < text.length := (headD_drop_ne hnz (k + 1) (by omega)).1 (by rw [hc2, h58]; decide)
      have hdk1 := drop_cons_headD hk1
      rw [hc2, h58] at hdk1
      rw [hdk1] at hP
      simp only [colonTail, ite_true, hst3] at hP
      refine WpD.ite_true_seq (by
        wp_eval [State.updLocal, hs, hm]
        rw [show cp + (k : Int) + 1 = cp + ((k + 1 : Nat) : Int) by omega]
        exact ⟨hb1, by rw [hrd1]; exact h58⟩) ?_
      refine WpD.seq_assoc ?_
      have hrd2 := E.cread hag hcl (k + 2) (by omega)
      have hb2 : 0 ≤ cp + ((k + 2 : Nat) : Int) ∧ (cp + ((k + 2 : Nat) : Int)).toNat < C.length := by omega
      by_cases h3 : (text.drop (k + 2)).headD 0 = 58
      · refine WpD.ite_true_seq (by
          wp_eval [State.updLocal, hs, hm]
          rw [show cp + (k : Int) + 2 = cp + ((k + 2 : Nat) : Int) by omega]
          exact ⟨hb2, by rw [hrd2]; exact h3⟩) ?_
        refine retv_seq (v := 0) (by wp_eval) ?_
        refine aq_ret0 hcnt (cs := st2.cells) ?_ _ C (by simp [State.updLocal, hV]) (by simp [State.updLocal, hA]) hag
        rw [hP, ifPos h3]
      · refine WpD.ite_false_seq (by
          wp_eval [State.updLocal, hs, hm]
          rw [show cp + (k : Int) + 2 = cp + ((k + 2 : Nat) : Int) by omega]
          exact ⟨hb2, by rw [hrd2]; exact h3⟩) ?_
        refine WpD.skip_seq ?_
        refine WpD.seq_assoc ?_
        refine WpD.lassign_seq (v := cp + ((k + 1 : Nat) : Int)) (by wp_eval [hs]; omega) ?_
        rw [ifNeg h3, norm_eq, Int.emod_eq_of_lt hz0 (by omega)] at hP
        have hzz : st3.zeroBlocks = st2.zeroBlocks := by rw [← hst3]
        simp only [← hzz] at hP
        refine WpD.seq _ (zero_loop E _ st3 (hS3 _ (by simp [State.updLocal, upd, hai])
            (by simp [State.updLocal, upd, hcbi]) (by simp [State.updLocal, upd])
            (by simp [State.updLocal, upd, hzb]) (by simp [State.updLocal]))
          (by simp [State.updLocal, upd, ha]) ?_) ?_
        · intro cs τ' C' e1 e2 e3 e4
          refine aq_ret0 hcnt (cs := cs) ?_ τ' C' e2 e3 e4
          rw [hP, e1]
        · rintro τ4 ⟨st4, hz4, hS4, hloc⟩
          have l_brk := hloc "brk" (by decide) (by decide) (by decide)
          refine WpD.ite_true (by wp_eval [l_brk, State.updLocal, upd, hbrk]) ?_
          refine WpD.lassign (v := cp + ((k + 2 : Nat) : Int)) (by
            wp_eval [hloc "s" (by decide) (by decide) (by decide), State.updLocal, upd]; omega) ?_
          refine ⟨by simp [State.updLocal, upd, hloc "addr" (by decide) (by decide) (by decide), ha],
            by simp [State.updLocal, upd, hloc "check_ipv4_mapped" (by decide) (by decide) (by decide), hck],
            Or.inl ⟨by simp [State.updLocal, upd, l_brk, hbrk],
              by simp [State.updLocal, upd, hloc "jumped" (by decide) (by decide) (by decide), hjmp],
              st4, k + 2, by omega, by simp [State.updLocal, upd], ?_, ?_⟩⟩
          · obtain ⟨e1, e2, e3, e4, rest⟩ := hS4
            exact ⟨by simp [State.updLocal, upd, e1], by simp [State.updLocal, upd, e2],
              by simp [State.updLocal, upd, e3], by simp [State.updLocal, upd, e4], rest⟩
          · rw [hP, hz4]
    · refine WpD.ite_false_seq (by
        wp_eval [State.updLocal, hs, hm]
        rw [show cp + (k : Int) + 1 = cp + ((k + 1 : Nat) : Int) by omega]
        exact ⟨hb1, by rw [hrd1]; exact h58⟩) ?_
      refine WpD.skip_seq ?_
      refine WpD.ite_true (by wp_eval [State.updLocal, upd, hbrk]) ?_
      refine WpD.lassign (v := cp + ((k + 1 : Nat) : Int)) (by wp_eval [State.updLocal, upd, hs]; omega) ?_
      refine ⟨by simp [State.updLocal, upd, ha], by simp [State.updLocal, upd, hck],
        Or.inl ⟨by simp [State.updLocal, upd, hbrk], by simp [State.updLocal, upd, hjmp],
          st3, k + 1, by omega, by simp [State.updLocal, upd], ?_, ?_⟩⟩
      · exact hS3 _ (by simp [State.updLocal, upd, hai]) (by simp [State.updLocal, upd, hcbi])
          (by simp [State.updLocal, upd]) (by simp [State.updLocal, upd, hzb]) (by simp [State.updLocal])
      · rw [hP]
        generalize text.drop (k + 1) = R at hc2
        cases R with
        | nil => simp [colonTail, hst3]
        | cons c2' rest2 =>
          simp only [List.headD_cons] at hc2
          subst hc2
          simp [colonTail, h58, hst3]

theorem takeWhile_drop_eq (L : List Int) : ∀ (T : List Int) (p : Nat), (∀ x ∈ T, x ≠ 0) →
    (∀ i, i ≤ T.length → L[p + i]?.getD 0 = (T.drop i).headD 0) →
    (L.drop p).takeWhile (· ≠ 0) = T
  | [], p, _, hget => by
    have h0 := hget 0 (by simp)
    simp only [Nat.add_zero, List.drop_nil, List.headD_nil] at h0
    by_cases hp : p < L.length
    · rw [List.drop_eq_getElem_cons hp, List.takeWhile_cons]
      have hx : L[p] = 0 := by rw [List.getElem?_eq_getElem hp] at h0; exact h0
      simp [hx]
    · rw [List.drop_of_length_le (by omega)]; rfl
  | x :: T, p, hnz, hget => by
    have h0 := hget 0 (by simp)
    simp only [Nat.add_zero, List.drop_zero, List.headD_cons] at h0
    have hp : p < L.length := Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by omega)] at h0
      exact hnz x (by simp) h0.symm
    rw [List.drop_eq_getElem_cons hp, List.takeWhile_cons]
    have hx : L[p] = x := by rw [List.getElem?_eq_getElem hp] at h0; exact h0
    rw [hx, ifPos (by simp [hnz x (by simp)])]
    congr 1
    refine takeWhile_drop_eq L T (p + 1) (fun y hy => hnz y (by simp [hy])) fun i hi => ?_
    have := hget (i + 1) (by simp; omega)
    rw [show p + (i + 1) = p + 1 + i by omega] at this
    simpa using this

theorem AEnv.textC {γ cp addr text cells M h} (E : AEnv γ cp addr text cells M h) {C cs : List Int}
    (hag : AgreeBelow C (writeBlock M addr cs) h) (hcs : cs.length = 4) (j : Nat) (hj : j ≤ text.length) :
    (C.drop (cp + j).toNat).takeWhile (· ≠ 0) = text.drop j := by
  have := E.hcp
  refine takeWhile_drop_eq C _ _ (fun x hx => E.text_nz x (List.mem_of_mem_drop hx)) fun i hi => ?_
  simp only [List.length_drop] at hi
  have := E.cread hag hcs (j + i) (by omega)
  rw [show (cp + j).toNat + i = (cp + ((j + i : Nat) : Int)).toNat by omega, this, List.drop_drop]

theorem parse_colon_some {check : Int} {st : Ip6Model.AtonSt} {rest : List Int} {val : Int}
    (hc : check ≠ 0) (h6 : (Ip6Model.afterColon st).cbi = 6) (hv : Ip4Model.ip4Aton rest = some val) :
    Ip6Model.parse check st (58 :: rest) = .done { Ip6Model.afterColon st with
      cells := (Ip6Model.afterColon st).cells.set 3 (htonl (htonl val)),
      cbi := BV.binaryTotal 32 .add (Ip6Model.afterColon st).cbi 1 } true := by
  have hm : (if check ≠ 0 ∧ (Ip6Model.afterColon st).cbi = (6 : Int) then Ip4Model.ip4Aton rest else none) = some val := by
    rw [ifPos ⟨hc, h6⟩, hv]
  conv => lhs; unfold Ip6Model.parse
  simp only [ite_true, hm]

theorem agree_trans' {X Y Z : List Int} {h : Int} (h1 : AgreeBelow X Y h) (h2 : AgreeBelow Y Z h) :
    AgreeBelow X Z h :=
  ⟨h1.1.trans h2.1, fun a ha => (h1.2 a ha).trans (h2.2 a ha)⟩

theorem agree_set_above {X C : List Int} {h v : Int} (hh : 0 ≤ h) (hlt : h < C.length)
    (h1 : AgreeBelow X (C.set h.toNat v) (h + 1)) : AgreeBelow X C h ∧ X[h.toNat]?.getD 0 = v := by
  refine ⟨⟨by rw [h1.1, List.length_set], fun a ha => ?_⟩, ?_⟩
  · rw [h1.2 a (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Lib.getD_set,
      ifNeg (by omega)]
  · have := h1.2 h.toNat (by omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Lib.getD_set, ifPos ⟨rfl, by omega⟩] at this
    exact this

theorem mapped_tail {γ : GlobalState} {cp addr : Int} {text cells M : List Int} {h zb check : Int}
    (E : AEnv γ cp addr text cells M h) (hcnt : Ip6Model.countColons 8 text = some (zb, check))
    (τ : State) (st st2 : Ip6Model.AtonSt) (hst2 : Ip6Model.afterColon st = st2) (k : Nat) (C : List Int)
    (hV : τ.glob.vars = γ.vars) (hA : τ.glob.arrs = upd γ.arrs "mem" C)
    (hag : AgreeBelow C (writeBlock M addr st2.cells) h)
    (ha : τ.loc "addr" = addr) (hck : τ.loc "check_ipv4_mapped" = check) (hbrk : τ.loc "brk" = 0)
    (hjmp : τ.loc "jumped" = 0) (hs : τ.loc "s" = cp + k)
    (hai : τ.loc "addr_index" = st2.addrIndex) (hcbi : τ.loc "current_block_index" = st2.cbi)
    (hcbv : τ.loc "current_block_value" = st2.cbv) (hzb : τ.loc "zero_blocks" = st2.zeroBlocks)
    (hcl : st2.cells.length = 4) (hc1 : 1 ≤ st2.cbi) (hc8 : st2.cbi ≤ 8) (hai2 : st2.addrIndex = st2.cbi / 2)
    (hv0 : 0 ≤ st2.cbv) (hv1 : st2.cbv < 4294967296)
    (hz0 : 0 ≤ st2.zeroBlocks) (hz1 : st2.zeroBlocks < 4294967296)
    (hk : k < text.length) (hdk : text.drop k = 58 :: text.drop (k + 1))
    (hpar : Ip6Model.parse check st (text.drop k) = Ip6Model.parse check (startSt zb cells) text) :
    WpD TL GL (WHEN (V "check_ipv4_mapped" !=? 0) (
        WHEN (V "current_block_index" ==? 6) (
          "mark" ::= G "heap_top" ;;
          "ip4" ::= CALL "arena_alloc" [1] ;;
          WHEN (V "ip4" <? 0) FAIL ;;
          "ret" ::= CALL "ip4addr_aton" [V "s" + 1, V "ip4"] ;;
          WHEN (V "ret" !=? 0) (
            IF (V "addr" !=? 0) (
              "h" ::= CALL "lwip_htonl" [A "mem" (V "ip4")] ;;
              "mem"⟦V "addr" + 3⟧ ::= V "h" ;;
              "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
              "jumped" ::= 1 ;;
              "brk" ::= 1) (
              G "heap_top" ::= V "mark" ;;
              RETURN 1)) ;;
          G "heap_top" ::= V "mark")) ;;
      (WHEN (V "brk" ==? 0) (
        "current_block_value" ::= BV.lit 32 0 ;;
        WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0) ;;
        WHEN (A "mem" (V "s" + 1) ==? 58) (
          WHEN (A "mem" (V "s" + 2) ==? 58) (RETURN 0) ;;
          "s" ::= V "s" + 1 ;;
          WHILE (BV.ult 32 0 (V "zero_blocks")) (
            "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1 ;;
            IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
              "addr_index" ::= BV.add 32 (V "addr_index") 1) (
              WHEN (V "addr" !=? 0) ("mem"⟦V "addr" + V "addr_index"⟧ ::= 0)) ;;
            "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
            WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0)))) ;;
      WHEN (V "brk" ==? 0) ("s" ::= V "s" + 1)))
      (onOk (PInv γ cp addr text cells M h zb check) (AQ γ addr text cells M h)) τ := by
  have := E.hcph; have := E.hcp; have := E.hroom; have := E.ha1; have := E.hah; have := E.hh0
  have hCl := agree_len hag hcl (by omega) (by omega)
  have hm : τ.glob.arrs "mem" = C := by rw [hA]; simp [upd]
  by_cases hmp : check ≠ 0 ∧ st2.cbi = 6
  · refine WpD.ite_true_seq (by wp_eval [hck]; exact hmp.1) ?_
    refine WpD.ite_true_seq (by wp_eval [hcbi, hmp.2]) ?_
    ra
    refine WpD.lassign_seq (v := h) (by wp_eval [hV, E.hh]) ?_
    wp_call
    case pre => trivial
    case post =>
    rintro v γ1 h1
    simp only [ArenaAlloc.spec] at h1
    rw [ifNeg (by wp_eval [hV, E.hh, E.hcap, hm, hCl]; omega)] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [State.updLocal, hV, E.hh]
    ra
    refine WpD.ite_false_seq (by wp_eval; omega) ?_
    refine WpD.skip_seq ?_
    ra
    have htx : (C.drop (cp + ((k + 1 : Nat) : Int)).toNat).takeWhile (· ≠ 0) = text.drop (k + 1) :=
      E.textC hag hcl (k + 1) (by omega)
    wp_call
    case pre =>
      have htx' : (C.drop (cp + (k : Int) + 1).toNat).takeWhile (· ≠ 0) = text.drop (k + 1) := by
        rw [show cp + (k : Int) + 1 = cp + ((k + 1 : Nat) : Int) by omega]; exact htx
      simp only [Ip4Aton.spec, BelowArena, ArenaRoom, IP4_ADDR_CELLS, TextBelowArena, memory, textAt,
        Int.ofNat_eq_natCast, Globals.setVar, hA, hs, upd, ite_true, htx', List.length_drop, hV, E.hh, E.hcap, hCl]
      refine ⟨⟨by omega, by omega, by omega⟩, by omega, ⟨by omega, by omega, by omega⟩, by simp, by omega,
        by simp; omega⟩
    case post =>
    rintro v γ2 ⟨X, rfl, hX⟩
    have htx' : (C.drop (cp + (k : Int) + 1).toNat).takeWhile (· ≠ 0) = text.drop (k + 1) := by
      rw [show cp + (k : Int) + 1 = cp + ((k + 1 : Nat) : Int) by omega]; exact htx
    simp only [textAt, memory, Globals.setVar, hA, hs, upd, ite_true, htx', hV, E.hh] at hX
    have hV2 : (Globals.setVar τ.glob "heap_top" (h + 1)).vars = upd γ.vars "heap_top" (h + 1) := by
      simp [Globals.setVar, hV]
    have hVr : upd (upd γ.vars "heap_top" (h + 1)) "heap_top" h = γ.vars := by
      rw [Lib.upd_upd_same]; exact upd_self_of E.hh
    cases e : Ip4Model.ip4Aton (text.drop (k + 1)) with
    | none =>
      rw [e] at hX
      obtain ⟨rfl, hX⟩ := hX
      ra
      refine WpD.ite_false_seq (by wp_eval) ?_
      refine WpD.skip_seq ?_
      refine WpD.gassign_seq (v := h) (by wp_eval) ?_
      refine colon_rest E hcnt _ st st2 hst2 k X (by simp [State.updGVar, withMemory, Globals.putArr, hV2, hVr])
        (by simp [State.updGVar, withMemory, Globals.putArr, Globals.setVar, hA, Lib.upd_upd_same]) (agree_trans hX hag)
        (by simp [State.updGVar, upd, ha]) (by simp [State.updGVar, upd, hck]) (by simp [State.updGVar, upd, hbrk])
        (by simp [State.updGVar, upd, hjmp]) (by simp [State.updGVar, upd, hs]) (by simp [State.updGVar, upd, hai])
        (by simp [State.updGVar, upd, hcbi]) (by simp [State.updGVar, upd, hzb]) hcl hc1 hc8 hai2 hz0 hz1 hk hdk hpar ?_
      rw [e]; simp
    | some val =>
      rw [e] at hX
      obtain ⟨rfl, hX⟩ := hX
      obtain ⟨hXC, hXh⟩ := agree_set_above E.hh0 (by omega) hX
      have hXl : X.length = M.length := by rw [hXC.1, hCl]
      ra
      refine WpD.ite_true_seq (by wp_eval) ?_
      refine WpD.ite_true_seq (by wp_eval [ha]; omega) ?_
      ra
      refine htonl_call "h" _ (htonl val) (by wp_eval [withMemory, Globals.putArr, hXl, hXh]; omega) ?_
      ra
      refine WpD.store_seq (v := htonl (htonl val)) (by wp_value [ha]) (by wp_eval) (by omega)
        (by wp_eval [withMemory, Globals.putArr, hXl]; omega) ?_
      ra
      refine WpD.lassign_seq (v := 7) (by wp_eval [hcbi, hmp.2]) ?_
      ra
      refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
      refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
      refine WpD.gassign_seq (v := h) (by wp_eval) ?_
      refine WpD.ite_false_seq (by wp_eval) ?_
      refine WpD.skip_seq ?_
      refine WpD.ite_false (by wp_eval) ?_
      refine WpD.skip ⟨by simp [State.updGVar, State.updArr, State.updLocal, upd, ha],
        by simp [State.updGVar, State.updArr, State.updLocal, upd, hck], Or.inr ⟨by simp [State.updGVar, State.updArr, State.updLocal, upd],
        { st2 with cells := st2.cells.set 3 (htonl (htonl val)), cbi := BV.binaryTotal 32 .add st2.cbi 1 }, true, ?_,
        by simp [State.updGVar, State.updArr, State.updLocal, upd], ?_⟩⟩
      · rw [← hpar, hdk, ← hst2]; exact parse_colon_some hmp.1 (by rw [hst2]; exact hmp.2) e
      · have hb7 : BV.binaryTotal 32 .add st2.cbi 1 = 7 := by rw [bt_add, hmp.2]; rfl
        refine ⟨by simp [State.updGVar, State.updArr, State.updLocal, upd, hai],
          by simp [State.updGVar, State.updArr, State.updLocal, upd, hb7],
          by simp [State.updGVar, State.updArr, State.updLocal, upd, hcbv],
          by simp [State.updGVar, State.updArr, State.updLocal, upd, hzb], by simp [hcl], by simp [hb7],
          by simp [hb7], by simp [hb7]; omega, hv0, hv1, hz0, hz1,
          by simp [State.updGVar, State.updArr, State.updLocal, withMemory, Globals.putArr, hV2, hVr],
          X.set (addr + 3).toNat (htonl (htonl val)), by simp [State.updGVar, State.updArr, State.updLocal,
            withMemory, Globals.putArr, Globals.setVar, hA, Lib.upd_upd_same, upd], ?_⟩
        exact agree_store (agree_trans' hXC hag) hcl (by omega) (by omega) 3 (by omega) _
  · have hmn : ¬ (check ≠ 0 ∧ st2.cbi = 6 ∧ (Ip4Model.ip4Aton (text.drop (k + 1))).isSome) :=
      fun hc => hmp ⟨hc.1, hc.2.1⟩
    have tail : WpD TL GL (WHEN (V "brk" ==? 0) (
        "current_block_value" ::= BV.lit 32 0 ;;
        WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0) ;;
        WHEN (A "mem" (V "s" + 1) ==? 58) (
          WHEN (A "mem" (V "s" + 2) ==? 58) (RETURN 0) ;;
          "s" ::= V "s" + 1 ;;
          WHILE (BV.ult 32 0 (V "zero_blocks")) (
            "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1 ;;
            IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
              "addr_index" ::= BV.add 32 (V "addr_index") 1) (
              WHEN (V "addr" !=? 0) ("mem"⟦V "addr" + V "addr_index"⟧ ::= 0)) ;;
            "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
            WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0)))) ;;
      WHEN (V "brk" ==? 0) ("s" ::= V "s" + 1))
      (onOk (PInv γ cp addr text cells M h zb check) (AQ γ addr text cells M h)) τ :=
      colon_rest E hcnt τ st st2 hst2 k C hV hA hag ha hck hbrk hjmp hs hai hcbi hzb hcl hc1 hc8 hai2 hz0 hz1
        hk hdk hpar hmn
    by_cases hc0 : check = 0
    · refine WpD.ite_false_seq (by wp_eval [hck, hc0]) ?_
      exact WpD.skip_seq tail
    · refine WpD.ite_true_seq (by wp_eval [hck]; exact hc0) ?_
      refine WpD.ite_false_seq (by wp_eval [hcbi]; exact fun h6 => hmp ⟨hc0, h6⟩) ?_
      exact WpD.skip_seq tail

theorem afterColon_facts (st : Ip6Model.AtonSt) (hcl : st.cells.length = 4) (hc0 : 0 ≤ st.cbi)
    (hc7 : st.cbi ≤ 7) (hai2 : st.addrIndex = st.cbi / 2) :
    (Ip6Model.afterColon st).cells = (Ip6Model.storeBlock st).cells ∧
    (Ip6Model.afterColon st).addrIndex = (Ip6Model.storeBlock st).addrIndex ∧
    (Ip6Model.afterColon st).cbi = st.cbi + 1 ∧ (Ip6Model.afterColon st).cbv = st.cbv ∧
    (Ip6Model.afterColon st).zeroBlocks = st.zeroBlocks ∧
    (Ip6Model.afterColon st).cells.length = 4 ∧
    (Ip6Model.afterColon st).addrIndex = (Ip6Model.afterColon st).cbi / 2 := by
  have hand : BV.binaryTotal 32 .and st.cbi 1 = st.cbi % 2 := by rw [bt_and]; exact band_1 _
  unfold Ip6Model.afterColon Ip6Model.storeBlock
  simp only [hand]
  split
  · simp [bt_add, hcl]; omega
  · simp [bt_add, hcl]; omega

theorem parse_loop {γ : GlobalState} {cp addr : Int} {text cells M : List Int} {h zb check : Int}
    (E : AEnv γ cp addr text cells M h) (hcnt : Ip6Model.countColons 8 text = some (zb, check))
    (σ : State) (hI : PInv γ cp addr text cells M h zb check σ) :
    WpD TL GL (WHILE (V "brk" ==? 0 &&? A "mem" (V "s") !=? 0) (
    IF (A "mem" (V "s") ==? 58) (
      WHEN (V "addr" !=? 0) (
        IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
          "mem"⟦V "addr" + V "addr_index"⟧ ::= BV.bor 32 (A "mem" (V "addr" + V "addr_index")) (V "current_block_value") ;;
          "addr_index" ::= BV.add 32 (V "addr_index") 1) (
          "mem"⟦V "addr" + V "addr_index"⟧ ::= BV.shl 32 (V "current_block_value") 16)) ;;
      "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
      WHEN (V "check_ipv4_mapped" !=? 0) (
        WHEN (V "current_block_index" ==? 6) (
          "mark" ::= G "heap_top" ;;
          "ip4" ::= CALL "arena_alloc" [1] ;;
          WHEN (V "ip4" <? 0) FAIL ;;
          "ret" ::= CALL "ip4addr_aton" [V "s" + 1, V "ip4"] ;;
          WHEN (V "ret" !=? 0) (
            IF (V "addr" !=? 0) (
              "h" ::= CALL "lwip_htonl" [A "mem" (V "ip4")] ;;
              "mem"⟦V "addr" + 3⟧ ::= V "h" ;;
              "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
              "jumped" ::= 1 ;;
              "brk" ::= 1) (
              G "heap_top" ::= V "mark" ;;
              RETURN 1)) ;;
          G "heap_top" ::= V "mark")) ;;
      WHEN (V "brk" ==? 0) (
        "current_block_value" ::= BV.lit 32 0 ;;
        WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0) ;;
        WHEN (A "mem" (V "s" + 1) ==? 58) (
          WHEN (A "mem" (V "s" + 2) ==? 58) (RETURN 0) ;;
          "s" ::= V "s" + 1 ;;
          WHILE (BV.ult 32 0 (V "zero_blocks")) (
            "zero_blocks" ::= BV.sub 32 (V "zero_blocks") 1 ;;
            IF (BV.band 32 (V "current_block_index") 1 !=? 0) (
              "addr_index" ::= BV.add 32 (V "addr_index") 1) (
              WHEN (V "addr" !=? 0) ("mem"⟦V "addr" + V "addr_index"⟧ ::= 0)) ;;
            "current_block_index" ::= BV.add 32 (V "current_block_index") 1 ;;
            WHEN (BV.ult 32 7 (V "current_block_index")) (RETURN 0))))) (
      IF (BV.cast 8 (A "mem" (V "s")) >=? 48 &&? BV.cast 8 (A "mem" (V "s")) <=? 57 ||? BV.cast 8 (A "mem" (V "s")) >=? 97 &&? BV.cast 8 (A "mem" (V "s")) <=? 102 ||? BV.cast 8 (A "mem" (V "s")) >=? 65 &&? BV.cast 8 (A "mem" (V "s")) <=? 70) (
        IF (BV.cast 8 (A "mem" (V "s")) >=? 48 &&? BV.cast 8 (A "mem" (V "s")) <=? 57) (
          "digit" ::= BV.cast 32 (A "mem" (V "s") - 48)) (
          IF (BV.cast 8 (A "mem" (V "s")) >=? 97 &&? BV.cast 8 (A "mem" (V "s")) <=? 122) (
            "digit" ::= BV.cast 32 (10 + (A "mem" (V "s") - 97))) (
            "digit" ::= BV.cast 32 (10 + (A "mem" (V "s") - 65)))) ;;
        "current_block_value" ::= BV.add 32 (BV.shl 32 (V "current_block_value") 4) (V "digit")) (
        "brk" ::= 1)) ;;
    WHEN (V "brk" ==? 0) ("s" ::= V "s" + 1)))
      (onOk (fun τ => τ.loc "addr" = addr ∧ ∃ (st : Ip6Model.AtonSt) (jumped : Bool),
        Ip6Model.parse check (startSt zb cells) text = .done st jumped ∧
        τ.loc "jumped" = (if jumped then 1 else 0) ∧ AtS γ addr M h τ st) (AQ γ addr text cells M h)) σ := by
  have hnz := E.text_nz
  have := E.hcph; have := E.hcp; have := E.hroom; have := E.ha1; have := E.hah
  wp_while (PInv γ cp addr text cells M h zb check)
  case init => exact hI
  case guard =>
    rintro τ ⟨ha, hck, ⟨hbrk, hjmp, st, k, hk, hs, ⟨-, -, -, -, hcl, -, -, -, -, -, -, -, -, C, hA, hag⟩, -⟩ | ⟨hbrk, -⟩⟩
    · have hrd := E.cread hag hcl k hk
      have hCl := agree_len hag hcl (by omega) (by omega)
      have hm : τ.glob.arrs "mem" = C := by rw [hA]; simp [upd]
      refine ⟨!decide ((text.drop k).headD 0 = 0), ?_⟩
      wp_eval [hbrk, hs, hm, hrd]
      omega
    · exact ⟨false, by wp_eval [hbrk]⟩
  case body =>
    rintro τ ⟨ha, hck, ⟨hbrk, hjmp, st, k, hk, hs, hS, hpar⟩ | ⟨hbrk, -⟩⟩ hg
    · obtain ⟨hai, hcbi, hcbv, hzb, hcl, hc0, hc7, hai2, hv0, hv1, hz0, hz1, hV, C, hA, hag⟩ := hS
      have hrd := E.cread hag hcl k hk
      have hCl := agree_len hag hcl (by omega) (by omega)
      have hm : τ.glob.arrs "mem" = C := by rw [hA]; simp [upd]
      have hb : 0 ≤ cp + (k : Int) ∧ (cp + (k : Int)).toNat < C.length := by omega
      wp_eval [hbrk, hs, hm, hrd, hb] at hg
      have hkl : k < text.length := (headD_drop_ne hnz k hk).1 hg
      have hdk := drop_cons_headD hkl
      generalize hc : (text.drop k).headD 0 = c at hrd hdk hg
      rw [hdk] at hpar
      by_cases h58 : c = 58
      · refine WpD.ite_true_seq (by wp_eval [hs, hm, hrd, hb, h58]) ?_
        ra
        refine WpD.ite_true_seq (by wp_eval [ha]; omega) ?_
        refine store_block E τ st C hai hcbi hcbv ha hcl hc0 hc7 hai2 hA hag ?_
        intro τ1 C1 e1 e2 e3 e4 e5
        obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := afterColon_facts st hcl hc0 hc7 hai2
        ra
        refine WpD.lassign_seq (v := st.cbi + 1) (by wp_eval [e5 "current_block_index" (by decide), hcbi]; omega) ?_
        ra
        subst h58
        refine mapped_tail E hcnt _ st _ rfl k C1 (by simp [State.updLocal, e1, hV]) (by simp [State.updLocal, e2])
          (by rw [f1]; exact e3) (by simp [State.updLocal, upd, e5 "addr" (by decide), ha])
          (by simp [State.updLocal, upd, e5 "check_ipv4_mapped" (by decide), hck])
          (by simp [State.updLocal, upd, e5 "brk" (by decide), hbrk])
          (by simp [State.updLocal, upd, e5 "jumped" (by decide), hjmp])
          (by simp [State.updLocal, upd, e5 "s" (by decide), hs]) (by simp [State.updLocal, upd, e4, f2])
          (by simp [State.updLocal, upd, f3]) (by simp [State.updLocal, upd, e5 "current_block_value" (by decide), hcbv, f4])
          (by simp [State.updLocal, upd, e5 "zero_blocks" (by decide), hzb, f5]) f6 (by omega) (by omega) f7
          (by omega) (by omega) (by omega) (by omega) hkl hdk (by rw [hdk]; exact hpar)
      · refine WpD.ite_false_seq (by wp_eval [hs, hm, hrd, hb]; exact h58) ?_
        have hsuc : ∀ τ1 : State, τ1.loc "s" = cp + k → τ1.loc "brk" = 0 →
            evalExpr (V "s" + 1) τ1 = .ok (cp + ((k + 1 : Nat) : Int)) := by
          intro τ1 e1 e2; wp_eval [e1]; omega
        by_cases hx : isXDigitB c = true
        · have hx' := hx
          simp only [isXDigitB, isDigitB, inRangeB, norm_eq, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, Int.reducePow] at hx'
          refine WpD.ite_true_seq (by wp_eval [hs, hm, hrd, hb]; omega) ?_
          ra
          have hpar' : Ip6Model.parse check (Ip6Model.addDigit st c) (text.drop (k + 1)) =
              Ip6Model.parse check (startSt zb cells) text := by
            rw [← hpar]; conv => rhs; unfold Ip6Model.parse
            simp [h58, hx]
          generalize hdm : (if isDigitB c = true then BV.norm 32 (c - 48)
            else if isLowerB c = true then BV.norm 32 (10 + (c - 97)) else BV.norm 32 (10 + (c - 65))) = dm
          have hadd : Ip6Model.addDigit st c = { st with cbv := BV.binaryTotal 32 .add (BV.binaryTotal 32 .shl st.cbv 4) dm } := by
            rw [← hdm]; rfl
          have fin : WpD TL GL ("current_block_value" ::= BV.add 32 (BV.shl 32 (V "current_block_value") 4) (V "digit") ;;
              WHEN (V "brk" ==? 0) ("s" ::= V "s" + 1))
              (onOk (PInv γ cp addr text cells M h zb check) (AQ γ addr text cells M h)) (τ.updLocal "digit" dm) := by
            refine WpD.lassign_seq (v := BV.binaryTotal 32 .add (BV.binaryTotal 32 .shl st.cbv 4) dm)
              (by wp_eval [hcbv, bt_add, bt_shl]) ?_
            refine WpD.ite_true (by wp_eval [hbrk]) ?_
            refine WpD.lassign (v := cp + ((k + 1 : Nat) : Int)) (by wp_eval [hs]; omega) ?_
            refine ⟨by simp [State.updLocal, upd, ha], by simp [State.updLocal, upd, hck],
              Or.inl ⟨by simp [State.updLocal, upd, hbrk], by simp [State.updLocal, upd, hjmp],
              Ip6Model.addDigit st c, k + 1, by omega, by simp [State.updLocal, upd], ?_, hpar'⟩⟩
            rw [hadd]
            exact ⟨by simp [State.updLocal, upd, hai], by simp [State.updLocal, upd, hcbi],
              by simp [State.updLocal, upd], by simp [State.updLocal, upd, hzb], hcl, hc0, hc7, hai2,
              by simp [bt_add]; omega, by simp [bt_add]; omega, hz0, hz1, by simp [State.updLocal, hV],
              C, by simp [State.updLocal, hA], hag⟩
          by_cases hd : isDigitB c = true
          · have hd' := hd
            simp only [isDigitB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq, Int.reducePow] at hd'
            refine WpD.ite_true_seq (by wp_eval [hs, hm, hrd, hb]; omega) ?_
            refine WpD.lassign_seq (v := dm) (by rw [← hdm, ifPos hd]; wp_eval [hs, hm, hrd, hb, norm_eq]) fin
          · have hd' := hd
            simp only [isDigitB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq, Int.reducePow] at hd'
            refine WpD.ite_false_seq (by wp_eval [hs, hm, hrd, hb]; omega) ?_
            by_cases hl : isLowerB c = true
            · have hl' := hl
              simp only [isLowerB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq, Int.reducePow] at hl'
              refine WpD.ite_true_seq (by wp_eval [hs, hm, hrd, hb]; omega) ?_
              refine WpD.lassign_seq (v := dm) (by rw [← hdm, ifNeg hd, ifPos hl]; wp_eval [hs, hm, hrd, hb, norm_eq]) fin
            · have hl' := hl
              simp only [isLowerB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq, Int.reducePow] at hl'
              refine WpD.ite_false_seq (by wp_eval [hs, hm, hrd, hb]; omega) ?_
              refine WpD.lassign_seq (v := dm) (by rw [← hdm, ifNeg hd, ifNeg hl]; wp_eval [hs, hm, hrd, hb, norm_eq]) fin
        · have hx' := hx
          simp only [isXDigitB, isDigitB, inRangeB, norm_eq, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, Int.reducePow] at hx'
          refine WpD.ite_false_seq (by wp_eval [hs, hm, hrd, hb]; omega) ?_
          refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
          refine WpD.ite_false (by wp_eval) ?_
          refine WpD.skip ⟨by simp [State.updLocal, upd, ha], by simp [State.updLocal, upd, hck],
            Or.inr ⟨by simp [State.updLocal, upd], st, false, ?_, by simp [State.updLocal, upd, hjmp], ?_⟩⟩
          · rw [← hpar]; conv => lhs; unfold Ip6Model.parse
            simp [h58, hx]
          · exact ⟨by simp [State.updLocal, upd, hai], by simp [State.updLocal, upd, hcbi],
              by simp [State.updLocal, upd, hcbv], by simp [State.updLocal, upd, hzb], hcl, hc0, hc7, hai2,
              hv0, hv1, hz0, hz1, by simp [State.updLocal, hV], C, by simp [State.updLocal, hA], hag⟩
    · wp_eval [hbrk] at hg
  case exit =>
    rintro τ ⟨ha, hck, ⟨hbrk, hjmp, st, k, hk, hs, hS, hpar⟩ | ⟨hbrk, st, jumped, hp, hj, hS⟩⟩ hg
    · obtain ⟨-, -, -, -, hcl, -, -, -, -, -, -, -, -, C, hA, hag⟩ := id hS
      have hrd := E.cread hag hcl k hk
      have hCl := agree_len hag hcl (by omega) (by omega)
      have hm : τ.glob.arrs "mem" = C := by rw [hA]; simp [upd]
      have hb : 0 ≤ cp + (k : Int) ∧ (cp + (k : Int)).toNat < C.length := by omega
      wp_eval [hbrk, hs, hm, hrd, hb] at hg
      have hkl : k = text.length := Classical.byContradiction fun hne =>
        (headD_drop_ne hnz k hk).2 (by omega) hg
      subst hkl
      refine ⟨ha, st, false, ?_, by simp [hjmp], hS⟩
      rw [← hpar, List.drop_length]; rfl
    · exact ⟨ha, st, jumped, hp, hj, hS⟩

theorem map_take_set (cs : List Int) (i : Nat) (hi : i < cs.length) :
    ((cs.take i).map htonl ++ cs.drop i).set i (htonl (cs.getD i 0)) =
      (cs.take (i + 1)).map htonl ++ cs.drop (i + 1) := by
  have hd := List.drop_eq_getElem_cons hi
  rw [hd, List.set_append_right _ _ (by simp; omega), List.length_map, List.length_take,
    Nat.min_eq_left (by omega), Nat.sub_self, List.set_cons_zero, List.take_add_one,
    List.getElem?_eq_getElem hi, List.map_append, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  rfl

theorem getD_map_take (cs : List Int) (i : Nat) (hi : i < cs.length) :
    ((cs.take i).map htonl ++ cs.drop i).getD i 0 = cs.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_map,
    List.length_take, Nat.min_eq_left (by omega), Nat.sub_self, List.getElem?_drop, Nat.add_zero,
    List.getD_eq_getElem?_getD]

theorem htonl_loop {γ : GlobalState} {cp addr : Int} {text cells M : List Int} {h : Int}
    (E : AEnv γ cp addr text cells M h) {Q : Exit → Prop} (σ : State) (cs : List Int) (C : List Int)
    (hcs : cs.length = 4) (hai : σ.loc "addr_index" = 0) (ha : σ.loc "addr" = addr)
    (hA : σ.glob.arrs = upd γ.arrs "mem" C) (hag : AgreeBelow C (writeBlock M addr cs) h) :
    WpD TL GL (WHILE (BV.ult 32 (V "addr_index") 4) (
      "h" ::= CALL "lwip_htonl" [A "mem" (V "addr" + V "addr_index")] ;;
      "mem"⟦V "addr" + V "addr_index"⟧ ::= V "h" ;;
      "addr_index" ::= BV.add 32 (V "addr_index") 1))
      (onOk (fun τ => τ.glob.vars = σ.glob.vars ∧ (∃ C', τ.glob.arrs = upd γ.arrs "mem" C' ∧
        AgreeBelow C' (writeBlock M addr (cs.map htonl)) h) ∧
        ∀ y, y ≠ "h" → y ≠ "addr_index" → τ.loc y = σ.loc y) Q) σ := by
  have := E.ha1; have := E.hah; have := E.hroom
  wp_while (fun τ => ∃ i : Nat, i ≤ 4 ∧ τ.loc "addr_index" = i ∧ τ.glob.vars = σ.glob.vars ∧
    (∃ C', τ.glob.arrs = upd γ.arrs "mem" C' ∧
      AgreeBelow C' (writeBlock M addr ((cs.take i).map htonl ++ cs.drop i)) h) ∧
    ∀ y, y ≠ "h" → y ≠ "addr_index" → τ.loc y = σ.loc y)
  case init => exact ⟨0, by omega, by simp [hai], rfl, ⟨C, hA, by simpa using hag⟩, fun _ _ _ => rfl⟩
  case guard => intro τ _; exact ⟨_, by wp_eval; rfl⟩
  case body =>
    rintro τ ⟨i, hi, hai', hV, ⟨C', hA', hag'⟩, hloc⟩ hg
    have hi4 : i < 4 := by wp_eval [hai'] at hg; omega
    have hl : ((cs.take i).map htonl ++ cs.drop i).length = 4 := by simp; omega
    have hm : τ.glob.arrs "mem" = C' := by rw [hA']; simp [upd]
    have hCl := agree_len hag' hl (by omega) (by omega)
    have hrd := E.wread hag' hl i hi4
    rw [getD_map_take cs i (by omega)] at hrd
    have haτ : τ.loc "addr" = addr := by rw [hloc _ (by decide) (by decide), ha]
    refine htonl_call "h" _ (cs.getD i 0) (by wp_eval [haτ, hai', hm, hrd, hCl]; omega) ?_
    refine WpD.store_seq (v := htonl (cs.getD i 0)) (by wp_value [haτ, hai']) (by wp_eval) (by omega)
      (by wp_eval [hm, hCl]; omega) ?_
    refine WpD.lassign (v := i + 1) (by wp_eval [hai']; omega) ?_
    refine ⟨i + 1, by omega, by simp [State.updLocal, upd], by simp [State.updLocal, State.updArr, hV],
      ⟨C'.set (addr + i).toNat (htonl (cs.getD i 0)),
      by simp [State.updLocal, State.updArr, hA', hm, Lib.upd_upd_same], ?_⟩,
      fun y h1 h2 => by simp [State.updLocal, State.updArr, upd, h1, h2, hloc y h1 h2]⟩
    have := agree_store hag' hl (by omega) (by omega) i hi4 (htonl (cs.getD i 0))
    rw [map_take_set cs i (by omega)] at this
    exact this
  case exit =>
    rintro τ ⟨i, hi, hai', hV, ⟨C', hA', hag'⟩, hloc⟩ hg
    have hi4 : i = 4 := by wp_eval [hai'] at hg; omega
    subst hi4
    refine ⟨hV, ⟨C', hA', ?_⟩, hloc⟩
    rwa [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil] at hag'

theorem ip6Aton_wp : ProcWp GL Ip6Aton.contract TL "ip6addr_aton" := by
  refine ⟨ip6addr_aton, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hlen with
  | [cp, addr], hl =>
  clear hl hlen
  simp only [Ip6Aton.contract, Ip6Aton.spec, ReturnSpec.toContract, Contract.returning] at hpre ⊢
  obtain ⟨⟨hcp0, -, hcph⟩, ha1, ⟨ha0, -, hah⟩, hdis, hcap, hh0, hh5⟩ := hpre
  simp only [IP6_ADDR_CELLS, memory, Int.ofNat_eq_natCast, Disjoint, textAt, region] at hcph hah hdis hcap hh5 ⊢
  rw [show calleeEntry γ ip6addr_aton [cp, addr] =
    ⟨γ, assignParams ["cp", "addr"] [cp, addr]⟩ from rfl]
  simp only [ip6addr_aton, ip6addr_atonBody]
  generalize hM : γ.arrs "mem" = M at *
  generalize hT : (M.drop cp.toNat).takeWhile (· ≠ 0) = text at *
  generalize hC : (M.drop addr.toNat).take (4 : Int).toNat = cells at *
  generalize hH : γ.vars "heap_top" = h at *
  rw [show (4 : Int).toNat = 4 from rfl] at hC
  have E : AEnv γ cp addr text cells M h :=
    ⟨hM, hH, hT, hC, hcp0, by omega, ha1, hah, by omega, hcap, hh0, by omega⟩
  have hcl := E.cells_len
  show WpD TL GL _ (AQ γ addr text cells M h) _
  refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
  ra
  refine WpD.lassign_seq (v := 8) (by wp_eval) ?_
  ra
  refine WpD.lassign_seq (v := cp) (by wp_eval [assignParams]) ?_
  ra
  refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
  ra
  refine WpD.seq _ (count_loop E _ rfl (by simp [State.updLocal, upd]) (by simp [State.updLocal, upd])
    (by simp [State.updLocal, upd]) (by simp [State.updLocal, upd])) ?_
  rintro τ ⟨hg, hloc, hz0, hz1, hcnt⟩
  generalize hzbv : τ.loc "zero_blocks" = zb at *
  generalize hck : τ.loc "check_ipv4_mapped" = check at *
  have l_cp : τ.loc "cp" = cp := by rw [hloc _ (by decide) (by decide) (by decide) (by decide)]; simp [State.updLocal, upd, assignParams]
  have l_a : τ.loc "addr" = addr := by rw [hloc _ (by decide) (by decide) (by decide) (by decide)]; simp [State.updLocal, upd, assignParams]
  refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
  refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
  refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
  refine WpD.lassign_seq (v := cp) (by wp_eval [l_cp]) ?_
  refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
  refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
  refine WpD.seq _ (parse_loop E hcnt _ ⟨by simp [State.updLocal, upd, l_a], by simp [State.updLocal, upd, hck],
    Or.inl ⟨by simp [State.updLocal, upd], by simp [State.updLocal, upd], startSt zb cells, 0, by omega,
      by simp [State.updLocal, upd], ⟨by simp [State.updLocal, upd, startSt], by simp [State.updLocal, upd, startSt],
      by simp [State.updLocal, upd, startSt], by simp [State.updLocal, upd, startSt, hzbv], hcl, Int.le_refl 0,
      by simp [startSt], rfl, Int.le_refl 0, by simp [startSt], hz0, hz1, by simp [State.updLocal, hg], M,
      by simp [State.updLocal, hg, upd_self_of hM], ?_⟩, rfl⟩⟩) ?_
  · simp only [startSt]; rw [← hC, wb_region ha0 (by omega)]; exact agree_refl M h
  rintro τ ⟨ha, st, jumped, hp, hj, hS⟩
  obtain ⟨hai, hcbi, hcbv, hzb, hcl', hc0, hc7, hai2, hv0, hv1, hz0', hz1', hV, C, hA, hag⟩ := hS
  have hres : Ip6Model.ip6Aton text cells =
      (let last := if jumped then st else Ip6Model.storeBlock st
       (if last.cbi = 7 then 1 else 0, last.cells.map htonl)) := by
    simp only [Ip6Model.ip6Aton, hcnt]
    rw [show (⟨0, 0, 0, zb, cells⟩ : Ip6Model.AtonSt) = startSt zb cells from rfl, hp]
  have fin : ∀ (τ1 : State) (last : Ip6Model.AtonSt) (C1 : List Int), last.cbi = st.cbi →
      last.cells.length = 4 → τ1.glob.vars = γ.vars → τ1.glob.arrs = upd γ.arrs "mem" C1 →
      AgreeBelow C1 (writeBlock M addr last.cells) h → τ1.loc "addr" = addr →
      τ1.loc "current_block_index" = st.cbi →
      Ip6Model.ip6Aton text cells = (if last.cbi = 7 then 1 else 0, last.cells.map htonl) →
      WpD TL GL (("addr_index" ::= BV.lit 32 0 ;;
        WHILE (BV.ult 32 (V "addr_index") 4) (
          "h" ::= CALL "lwip_htonl" [A "mem" (V "addr" + V "addr_index")] ;;
          "mem"⟦V "addr" + V "addr_index"⟧ ::= V "h" ;;
          "addr_index" ::= BV.add 32 (V "addr_index") 1)) ;;
        WHEN (V "current_block_index" !=? 7) (RETURN 0) ;;
        RETURN 1) (AQ γ addr text cells M h) τ1 := by
    intro τ1 last C1 e1 e2 e3 e4 e5 e6 e7 e8
    ra
    refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
    refine WpD.seq _ (htonl_loop E _ last.cells C1 e2 (by simp [State.updLocal, upd])
      (by simp [State.updLocal, upd, e6]) (by simp [State.updLocal, e4]) e5) ?_
    rintro τ2 ⟨hV2, ⟨C2, hA2, hag2⟩, hloc2⟩
    have l_cbi : τ2.loc "current_block_index" = st.cbi := by
      rw [hloc2 _ (by decide) (by decide)]; simp [State.updLocal, upd, e7]
    have hV2' : τ2.glob.vars = γ.vars := by rw [hV2]; simp [State.updLocal, e3]
    by_cases h7 : st.cbi = 7
    · refine WpD.ite_false_seq (by wp_eval [l_cbi, h7]) ?_
      refine WpD.skip_seq ?_
      refine WpD.retv (v := 1) (by wp_eval) ?_
      exact ⟨by rw [e8, e1, ifPos h7], C2, glob_eq hV2' hA2, by rw [e8]; exact hag2⟩
    · refine WpD.ite_true_seq (by wp_eval [l_cbi]; exact h7) ?_
      refine retv_seq (v := 0) (by wp_eval) ?_
      exact ⟨by rw [e8, e1, ifNeg h7], C2, glob_eq hV2' hA2, by rw [e8]; exact hag2⟩
  refine WpD.ite_true_seq (by wp_eval [ha]; omega) ?_
  ra
  cases jumped with
  | true =>
    refine WpD.ite_false_seq (by wp_eval [hj]) ?_
    refine WpD.skip_seq ?_
    exact fin τ st C rfl hcl' hV hA hag ha hcbi (by rw [hres]; rfl)
  | false =>
    refine WpD.ite_true_seq (by wp_eval [hj]) ?_
    refine store_block E τ st C hai hcbi hcbv ha hcl' hc0 hc7 hai2 hA hag ?_
    intro τ1 C1 e1 e2 e3 e4 e5
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := afterColon_facts st hcl' hc0 hc7 hai2
    have hsc : (Ip6Model.storeBlock st).cbi = st.cbi := by
      unfold Ip6Model.storeBlock; split <;> rfl
    exact fin τ1 (Ip6Model.storeBlock st) C1 hsc (by rw [← f1]; exact f6) (by rw [e1, hV]) e2 e3
      (by rw [e5 _ (by decide), ha]) (by rw [e5 _ (by decide), hcbi]) (by rw [hres]; rfl)

theorem lwip_ip6addr_aton_ok :
    LHL.WP.ProcWp (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable) Lwip.IntermediateSpecs.Ip6Aton.contract Lwip.Specs.library.table "ip6addr_aton" :=
  ip6Aton_wp
