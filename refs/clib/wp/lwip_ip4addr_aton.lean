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

theorem bt_add (w : Nat) (a b : Int) : BV.binaryTotal w .add a b = (a + b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_add]

theorem bt_mul (w : Nat) (a b : Int) : BV.binaryTotal w .mul a b = (a * b) % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_mul]

theorem bt_or (w : Nat) (a b : Int) :
    BV.binaryTotal w .or a b = (((a % 2 ^ w).toNat ||| (b % 2 ^ w).toNat : Nat) : Int) := by
  simp only [BV.binaryTotal, Lib.bvBinop_or]

theorem bt_shl (w : Nat) (a b : Int) :
    BV.binaryTotal w .shl a b = a * 2 ^ (b % 2 ^ w).toNat % 2 ^ w := by
  simp only [BV.binaryTotal, Lib.bvBinop_shl]

theorem rel_ule (w : Nat) (a b : Int) : BV.relation w .ule a b = decide (a % 2 ^ w ≤ b % 2 ^ w) :=
  Lib.bvCmp_ule

theorem rel_ult (w : Nat) (a b : Int) : BV.relation w .ult a b = decide (a % 2 ^ w < b % 2 ^ w) :=
  Lib.bvCmp_ult

def digitsLoop : Cmd :=
  WHILE (V "go2" ==? 1) (
    IF (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57) (
      IF (V "base" ==? 8 &&? BV.ule 32 8 (BV.cast 32 (V "c" - 48))) (
        "go2" ::= 0) (
        "val" ::= BV.add 32 (BV.mul 32 (V "val") (V "base")) (BV.cast 32 (V "c" - 48)) ;;
        "cp" ::= V "cp" + 1 ;;
        "c" ::= A "mem" (V "cp"))) (
      IF (V "base" ==? 16 &&? (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57 ||? BV.cast 8 (V "c") >=? 97 &&? BV.cast 8 (V "c") <=? 102 ||? BV.cast 8 (V "c") >=? 65 &&? BV.cast 8 (V "c") <=? 70)) (
        IF (BV.cast 8 (V "c") >=? 97 &&? BV.cast 8 (V "c") <=? 122) (
          "t" ::= 97) (
          "t" ::= 65) ;;
        "val" ::= BV.bor 32 (BV.shl 32 (V "val") 4) (BV.cast 32 (V "c" + 10 - V "t")) ;;
        "cp" ::= V "cp" + 1 ;;
        "c" ::= A "mem" (V "cp")) (
        "go2" ::= 0)))

def dgSt (σ : State) (S : List Int) (cp0 v : Int) (j : Nat) (t g : Int) : State :=
  { glob := σ.glob,
    loc := upd (upd (upd (upd (upd σ.loc "t" t) "val" v) "cp" (cp0 + j)) "c" ((S.drop j).headD 0)) "go2" g }

theorem digits_loop {F : ProcTable} {Γ : Contracts} (σ : State) (S : List Int) (cp0 base v0 : Int)
    (hbase : base = 8 ∨ base = 10 ∨ base = 16)
    (hcp : σ.loc "cp" = cp0) (hc : σ.loc "c" = S.headD 0) (hb : σ.loc "base" = base)
    (hv : σ.loc "val" = v0) (hg : σ.loc "go2" = 1)
    (hcp0 : 0 ≤ cp0) (hlt : cp0 + S.length < (σ.glob.arrs "mem").length)
    (hS : ∀ j : Nat, j ≤ S.length → (σ.glob.arrs "mem")[(cp0 + j).toNat]?.getD 0 = (S.drop j).headD 0)
    (hnz : ∀ x ∈ S, x ≠ 0) :
    WpD F Γ digitsLoop (okOnly fun τ => ∃ j t, j ≤ S.length ∧
      τ = dgSt σ S cp0 (Ip4Model.digits base v0 S).1 j t 0 ∧ S.drop j = (Ip4Model.digits base v0 S).2) σ := by
  wp_while (fun τ => ∃ j v t g, j ≤ S.length ∧ τ = dgSt σ S cp0 v j t g ∧
    ((g = 1 ∧ Ip4Model.digits base v (S.drop j) = Ip4Model.digits base v0 S) ∨
     (g = 0 ∧ (v, S.drop j) = Ip4Model.digits base v0 S)))
  case init =>
    refine ⟨0, v0, σ.loc "t", 1, by omega, ?_, Or.inl ⟨rfl, rfl⟩⟩
    have e1 : cp0 + ((0 : Nat) : Int) = σ.loc "cp" := by omega
    have e2 : (S.drop 0).headD 0 = σ.loc "c" := by simp [hc]
    simp only [dgSt, Lib.upd_eta, e1, e2, ← hv, ← hg]
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨j, v, t, g, hj, rfl, hI⟩ hgd
    wp_eval [dgSt] at hgd
    have hI' : g = 1 ∧ Ip4Model.digits base v (S.drop j) = Ip4Model.digits base v0 S := by
      rcases hI with h | ⟨rfl, _⟩
      · exact h
      · simp at hgd
    obtain ⟨rfl, hd⟩ := hI'
    have hbase' : (dgSt σ S cp0 v j t 1).loc "base" = base := by simp [dgSt, upd, hb]
    conv => arg 5; simp only [dgSt]
    rcases hSj : S.drop j with _ | ⟨c, rest⟩
    · -- the NUL: the part ends
      rw [hSj] at hd
      simp only [Ip4Model.digits] at hd
      wp_if h1
      wp_if h2
      refine WpD.lassign rfl ⟨j, v, t, 0, hj, ?_, Or.inr ⟨rfl, by rw [hSj, hd]⟩⟩
      simp only [dgSt, State.updLocal, Lib.upd_upd_same, hSj]
    · have hjS : j < S.length := by
        have := congrArg List.length hSj; simp at this; omega
      have hcS : c ∈ S := List.mem_of_mem_drop (by rw [hSj]; exact List.mem_cons_self ..)
      have hc0 := hnz c hcS
      have hrest : S.drop (j + 1) = rest := by
        rw [← List.drop_drop, hSj]; rfl
      have hnext : (σ.glob.arrs "mem")[(cp0 + j + 1).toNat]?.getD 0 = rest.headD 0 := by
        rw [← hrest, ← hS (j + 1) (by omega)]; congr 2; omega
      rw [hSj] at hd
      simp only [Ip4Model.digits] at hd
      simp only [List.headD_cons]
      have hstate : ∀ (v' t' g' : Int) (j' : Nat) (c' : Int), c' = (S.drop j').headD 0 →
          ({ glob := σ.glob, loc := upd (upd (upd (upd (upd σ.loc "t" t') "val" v') "cp" (cp0 + j')) "c" c') "go2" g' } : State)
            = dgSt σ S cp0 v' j' t' g' := by
        intro v' t' g' j' c' hc'; subst hc'; rfl
      by_cases hD : isDigitB c = true
      · rw [ifPos hD] at hd
        simp only [isDigitB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq] at hD
        refine WpD.ite_true (by wp_eval; omega) ?_
        by_cases h8 : base = 8 ∧ BV.relation 32 .ule 8 (BV.norm 32 (c - 48)) = true
        · rw [ifPos h8] at hd
          simp only [rel_ule, norm_eq, decide_eq_true_eq] at h8
          refine WpD.ite_true (by wp_eval [hb]; omega) ?_
          refine WpD.lassign rfl ⟨j, v, t, 0, hj, ?_, Or.inr ⟨rfl, by rw [hSj]; exact hd⟩⟩
          rw [← hstate v t 0 j c (by rw [hSj]; rfl)]
          simp only [State.updLocal, Lib.upd_upd_same]
        · rw [ifNeg h8] at hd
          simp only [rel_ule, norm_eq, decide_eq_true_eq] at h8
          refine WpD.ite_false (by wp_eval [hb]; omega) ?_
          refine WpD.lassign_seq (v := BV.binaryTotal 32 BvBinOp.add (BV.binaryTotal 32 BvBinOp.mul v base)
            (BV.norm 32 (c - 48))) (by wp_eval [hb, bt_add, bt_mul, norm_eq]) ?_
          wp_step
          refine WpD.lassign (v := rest.headD 0) (by wp_eval [hnext]; omega) ?_
          refine ⟨j + 1, _, t, 1, by omega, ?_, Or.inl ⟨rfl, by rw [hrest]; exact hd⟩⟩
          rw [← hstate _ t 1 (j + 1) (rest.headD 0) (by rw [hrest])]
          simp only [State.updLocal]
          congr 1
          funext x
          simp only [upd]
          repeat' split
          all_goals (try subst_vars)
          all_goals (first | rfl | omega | (simp_all; done))
      · rw [ifNeg hD] at hd
        simp only [isDigitB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq] at hD
        refine WpD.ite_false (by wp_eval; omega) ?_
        by_cases hX : base = 16 ∧ isXDigitB c = true
        · rw [ifPos hX] at hd
          simp only [isXDigitB, isDigitB, inRangeB, norm_eq, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hX
          refine WpD.ite_true (by wp_eval [hb]; omega) ?_
          refine WpD.seq (fun τ => τ = { glob := σ.glob, loc := upd (upd (upd (upd (upd (upd σ.loc "t" t)
              "val" v) "cp" (cp0 + j)) "c" c) "go2" 1) "t" (if isLowerB c = true then 97 else 65) }) ?_ ?_
          · by_cases hL : isLowerB c = true
            · have hL' := hL
              simp only [isLowerB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq] at hL'
              refine WpD.ite_true (by wp_eval; omega) (WpD.lassign rfl ?_)
              simp only [onOk, hL, ite_true]; rfl
            · have hL' := hL
              simp only [isLowerB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq] at hL'
              refine WpD.ite_false (by wp_eval; omega) (WpD.lassign rfl ?_)
              simp only [onOk, hL, ite_false]; rfl
          rintro τ rfl
          refine WpD.lassign_seq (v := BV.binaryTotal 32 BvBinOp.or (BV.binaryTotal 32 BvBinOp.shl v 4)
            (BV.norm 32 (c + 10 - if isLowerB c = true then 97 else 65))) (by wp_eval [bt_or, bt_shl, norm_eq]) ?_
          wp_step
          refine WpD.lassign (v := rest.headD 0) (by wp_eval [hnext]; omega) ?_
          refine ⟨j + 1, _, if isLowerB c = true then 97 else 65, 1, by omega, ?_,
            Or.inl ⟨rfl, by rw [hrest]; exact hd⟩⟩
          rw [← hstate _ _ 1 (j + 1) (rest.headD 0) (by rw [hrest])]
          simp only [State.updLocal]
          congr 1
          funext x
          simp only [upd]
          repeat' split
          all_goals (try subst_vars)
          all_goals (first | rfl | omega | (simp_all; done))
        · rw [ifNeg hX] at hd
          simp only [isXDigitB, isDigitB, inRangeB, norm_eq, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hX
          refine WpD.ite_false (by wp_eval [hb]; omega) ?_
          refine WpD.lassign rfl ⟨j, v, t, 0, hj, ?_, Or.inr ⟨rfl, by rw [hSj]; exact hd⟩⟩
          rw [← hstate v t 0 j c (by rw [hSj]; rfl)]
          simp only [State.updLocal, Lib.upd_upd_same]
  case exit =>
    rintro τ ⟨j, v, t, g, hj, rfl, hI⟩ hgd
    wp_eval [dgSt] at hgd
    rcases hI with ⟨rfl, _⟩ | ⟨rfl, hd⟩
    · simp at hgd
    · refine ⟨j, t, hj, ?_, ?_⟩ <;> rw [← hd]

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

theorem writeBlock_agree {M P : List Int} {h : Int} (hh : 0 ≤ h) (hfit : h.toNat + P.length ≤ M.length) :
    AgreeBelow (writeBlock M h P) M h :=
  ⟨writeBlock_length hfit, fun a ha => getD_writeBlock_out hfit (by omega)⟩

theorem ret_glob (τ : State) (γ : GlobalState) (X : List Int)
    (hV : τ.glob.vars = upd γ.vars "heap_top" (γ.vars "heap_top" + 4))
    (hA : τ.glob.arrs = upd γ.arrs "mem" X) (hmark : τ.loc "mark" = γ.vars "heap_top") :
    (τ.updGVar "heap_top" (τ.loc "mark")).glob = withMemory γ X := by
  simp only [State.updGVar, hV, hA, hmark, Lib.upd_upd_same, Lib.upd_eta, withMemory, Globals.putArr]

theorem retv_seq {F : ProcTable} {Γ : Contracts} {e : Expr} {c : Cmd} {Q : Exit → Prop} {σ : State}
    {v : Int} (h : evalExpr e σ = .ok v) (hq : Q (.ret (some v) σ)) : WpD F Γ (.seq (.retv e) c) Q σ :=
  WpD.seq (fun _ => False) (WpD.retv h hq) (fun _ h => h.elim)

/-- Closes `(if A then decide B else false) = b`-style guards by cases and `omega`. -/
macro "guard_omega" : tactic => `(tactic| (repeat' split) <;>
  (try simp only [decide_eq_false_iff_not, decide_eq_true_eq, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, Bool.not_eq_true, Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true] at *) <;> omega)

theorem agree_set {M P : List Int} {h a x : Int} (hh : 0 ≤ h) (hfit : h.toNat + P.length ≤ M.length)
    (ha : 0 ≤ a) (hah : a < h) :
    AgreeBelow ((writeBlock M h P).set a.toNat x) (M.set a.toNat x) h := by
  refine ⟨by rw [List.length_set, List.length_set, writeBlock_length hfit], fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Lib.getD_set, Lib.getD_set,
    writeBlock_length hfit, getD_writeBlock_out hfit (by omega)]

theorem getD_writeBlock_at {M P : List Int} {b : Int} (hb : 0 ≤ b) (hfit : b.toNat + P.length ≤ M.length)
    (i : Nat) (hi : i < P.length) : (writeBlock M b P)[(b + i).toNat]?.getD 0 = P[i]?.getD 0 := by
  rw [getD_writeBlock hfit, ifPos (by omega)]; congr 2; omega

def PartsInv (γ : GlobalState) (cp addr : Int) (τ : State) : Prop :=
  ∃ (parts : List Int) (k : Nat), parts.length ≤ 3 ∧ k ≤ (textAt γ cp).length ∧
    τ.glob.vars = upd γ.vars "heap_top" (γ.vars "heap_top" + 4) ∧
    τ.glob.arrs = upd γ.arrs "mem" (writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts) ∧
    τ.loc "cp" = cp + k ∧ τ.loc "c" = ((textAt γ cp).drop k).headD 0 ∧
    τ.loc "mark" = γ.vars "heap_top" ∧ τ.loc "parts" = γ.vars "heap_top" ∧
    τ.loc "pp" = γ.vars "heap_top" + parts.length ∧ τ.loc "addr" = addr ∧
    ((τ.loc "go" = 1 ∧ Ip4Model.partsLoop (4 - parts.length) parts ((textAt γ cp).drop k) =
        Ip4Model.partsLoop 4 [] (textAt γ cp)) ∨
     (τ.loc "go" = 0 ∧ Ip4Model.partsLoop 4 [] (textAt γ cp) = some (parts, τ.loc "val", (textAt γ cp).drop k)))

set_option hygiene false in
/-- A `return 0` of `ip4addr_aton` past the arena release, the model's answer `none` being `hn`. -/
macro "ret0_close" hn:term : tactic => `(tactic| (
  simp only [onOk, $hn:term]
  exact ⟨_, ret_glob _ γ _ (by first | exact hV | (simp only [State.updLocal]; exact hV))
    (by first | exact hA | (simp only [State.updLocal]; exact hA))
    (by wp_eval [hmark]), trivial, writeBlock_agree hh0 (by simp only [List.length_cons, List.length_nil] at *; omega)⟩))

set_option maxRecDepth 20000 in
theorem ip4Aton_wp : ProcWp GL Ip4Aton.contract TL "ip4addr_aton" := by
  refine ⟨ip4addr_aton, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hlen with
  | [cp, addr], hl =>
  clear hl hlen
  simp only [Ip4Aton.contract, Ip4Aton.spec, ReturnSpec.toContract, Contract.returning] at hpre ⊢
  obtain ⟨⟨hcp0, -, hcph⟩, ha1, ⟨-, -, hah⟩, hcap, hh0, hh4⟩ := hpre
  simp only [IP4_ADDR_CELLS, memory, Int.ofNat_eq_natCast] at *
  rw [show calleeEntry γ ip4addr_aton [cp, addr] =
    ⟨γ, assignParams ["cp", "addr"] [cp, addr]⟩ from rfl]
  simp only [ip4addr_aton, ip4addr_atonBody]
  have htl : ∀ k : Nat, k ≤ (textAt γ cp).length →
      (γ.arrs "mem")[(cp + k).toNat]?.getD 0 = ((textAt γ cp).drop k).headD 0 :=
    textAt_cells (γ.arrs "mem") cp hcp0 (by simp only [textAt, memory] at hcph; omega)
  have hnz := textAt_nz (γ.arrs "mem") cp
  wp_step
  wp_call
  case pre => trivial
  case post =>
  rintro v γ1 h1
  simp only [ArenaAlloc.spec] at h1
  rw [ifNeg (by wp_eval; omega)] at h1
  obtain ⟨rfl, rfl⟩ := h1
  refine WpD.ite_false_seq (by wp_eval; omega) ?_
  simp only [Globals.setVar]
  wp_step
  wp_step
  have htlen : cp + (textAt γ cp).length < (γ.arrs "mem").length := by
    simp only [textAt, memory] at hcph ⊢; omega
  refine WpD.lassign_seq (v := ((textAt γ cp).drop 0).headD 0) (by
    have := htl 0 (by omega)
    simp only [Int.natCast_zero, Int.add_zero] at this
    wp_eval
    exact ⟨⟨hcp0, by omega⟩, this⟩) ?_
  wp_step
  wp_while (PartsInv γ cp addr)
  case init =>
    refine ⟨[], 0, by simp, by omega, ?_, ?_, ?_⟩
    · rfl
    · simp only [State.updLocal, State.updGVar, writeBlock_nil (show (γ.vars "heap_top").toNat ≤ (γ.arrs "mem").length by omega),
        Lib.upd_eta]
    · wp_eval
      simp
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨parts, k, hp3, hk, hV, hA, hcp, hc, hmark, hparts, hpp, haddr, hI⟩ hg
    have hI' : τ.loc "go" = 1 ∧ Ip4Model.partsLoop (4 - parts.length) parts ((textAt γ cp).drop k) =
        Ip4Model.partsLoop 4 [] (textAt γ cp) := by
      rcases hI with h | ⟨h0, _⟩
      · exact h
      · wp_eval [h0] at hg
    clear hI
    obtain ⟨hgo, hloop⟩ := hI'
    have hmem : τ.glob.arrs "mem" = writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts := by
      rw [hA]; simp [upd]
    obtain ⟨fuel, hfuel⟩ : ∃ fuel, 4 - parts.length = fuel + 1 := ⟨3 - parts.length, by omega⟩
    rw [hfuel] at hloop
    generalize hP4 : Ip4Model.partsLoop 4 [] (textAt γ cp) = P4 at hloop
    simp only [Ip4Model.partsLoop] at hloop
    generalize hR : (textAt γ cp).drop k = R at hc hloop
    have hwl : (writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts).length = (γ.arrs "mem").length :=
      writeBlock_length (by omega)
    have htext : ∀ i : Nat, i ≤ (textAt γ cp).length →
        (writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts)[(cp + i).toNat]?.getD 0 =
          ((textAt γ cp).drop i).headD 0 := by
      intro i hi
      rw [getD_writeBlock_out (by omega) (by omega)]
      exact htl i hi
    by_cases hD : isDigitB (R.headD 0) = true
    · have hD' := hD
      simp only [isDigitB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq] at hD'
      refine WpD.ite_false_seq (by wp_eval [hc]; guard_omega) ?_
      have hRne : R ≠ [] := by intro h; rw [h] at hD'; simp at hD'
      have hkt : k < (textAt γ cp).length := by
        rcases Nat.lt_or_ge k (textAt γ cp).length with h | h
        · exact h
        · exfalso; apply hRne; rw [← hR]; exact List.drop_of_length_le h
      obtain ⟨c0, R1, hR1⟩ := List.exists_cons_of_ne_nil hRne
      wp_step
      wp_step
      wp_step
      refine WpD.seq (fun τ' => ∃ (base : Int) (off : Nat), (base = 8 ∨ base = 10 ∨ base = 16) ∧
          k + off ≤ (textAt γ cp).length ∧
          Ip4Model.part R = some (Ip4Model.digits base 0 ((textAt γ cp).drop (k + off))) ∧
          τ'.glob = τ.glob ∧ τ'.loc "cp" = cp + (k + off : Nat) ∧
          τ'.loc "c" = ((textAt γ cp).drop (k + off)).headD 0 ∧ τ'.loc "base" = base ∧
          τ'.loc "val" = 0 ∧ τ'.loc "mark" = γ.vars "heap_top" ∧ τ'.loc "parts" = γ.vars "heap_top" ∧
          τ'.loc "pp" = γ.vars "heap_top" + parts.length ∧ τ'.loc "addr" = addr ∧ τ'.loc "go" = 1) ?_ ?_
      · have hk1 : (textAt γ cp).drop (k + 1) = R1 := by
          rw [← List.drop_drop, hR, hR1]; rfl
        by_cases hz : c0 = 48
        · subst hz
          refine WpD.ite_true (by wp_eval [hc, hR1]) ?_
          wp_step
          wp_step
          refine WpD.seq_ok (P := fun τ' => τ' = _) (WpD.lassign (v := R1.headD 0) (by
            have := htext (k + 1) (by omega)
            rw [hk1] at this
            wp_eval [hcp, hmem, hwl]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [← this]; congr 2; omega) rfl) ?_
          rintro τ' rfl
          by_cases hx : R1.headD 0 = 120 ∨ R1.headD 0 = 88
          · have hR1ne : R1 ≠ [] := by intro h; rw [h] at hx; simp at hx
            have hk2 : k + 2 ≤ (textAt γ cp).length := by
              rcases Nat.lt_or_ge (k + 1) (textAt γ cp).length with h | h
              · omega
              · exfalso; apply hR1ne; rw [← hk1]; exact List.drop_of_length_le h
            refine WpD.ite_true (by wp_eval; omega) ?_
            wp_step
            wp_step
            refine WpD.lassign (v := ((textAt γ cp).drop (k + 2)).headD 0) (by
              have := htext (k + 2) hk2
              wp_eval [hcp, hmem, hwl]
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              rw [← this]; congr 2; omega) ?_
            refine ⟨16, 2, by omega, hk2, ?_, rfl, ?_⟩
            · have hk2' : (textAt γ cp).drop (k + 2) = R1.tail := by
                rw [show k + 2 = (k + 1) + 1 by omega, ← List.drop_drop, hk1, List.drop_one]
              rw [hR1, hk2']
              simp only [Ip4Model.part, List.headD_cons, List.tail_cons, show isDigitB 48 = true by decide,
                Bool.not_true, Bool.false_eq_true, ite_false, ite_true, hx]
            · wp_eval [hcp, hmark, hparts, hpp, haddr, hgo]
              omega
          · refine WpD.ite_false (by wp_eval; omega) ?_
            refine WpD.lassign rfl ?_
            refine ⟨8, 1, by omega, by omega, ?_, rfl, ?_⟩
            · rw [hR1, hk1]
              simp only [Ip4Model.part, List.headD_cons, List.tail_cons, show isDigitB 48 = true by decide,
                Bool.not_true, Bool.false_eq_true, ite_false, ite_true, hx]
            · wp_eval [hcp, hmark, hparts, hpp, haddr, hgo]
              exact ⟨by omega, by rw [hk1]⟩
        · refine WpD.ite_false (by wp_eval [hc, hR1]; exact hz) ?_
          refine WpD.skip ?_
          refine ⟨10, 0, by omega, by omega, ?_, rfl, ?_⟩
          · rw [hR1, Nat.add_zero, hR, hR1]
            have hD1 : isDigitB c0 = true := by rw [hR1] at hD; exact hD
            simp only [Ip4Model.part, List.headD_cons, hD1, hz, Bool.not_true, Bool.false_eq_true,
              ite_false]
          · wp_eval [hcp, hc, hmark, hparts, hpp, haddr, hgo, hR]
            simp only [Nat.add_zero, hR]
            exact ⟨trivial, trivial⟩
      · rintro τ' ⟨base, off, hbase, hko, hpart, hg', hcp', hc', hb', hv', hm', hpa', hpp', had', hgo'⟩
        rw [hpart] at hloop
        have hSlen : k + off + ((textAt γ cp).drop (k + off)).length = (textAt γ cp).length := by
          rw [List.length_drop]; omega
        have hmem' : τ'.glob.arrs "mem" = writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts := by
          rw [hg']; exact hmem
        have hSread : ∀ j : Nat, j ≤ ((textAt γ cp).drop (k + off)).length →
            ((τ'.updLocal "go2" 1).glob.arrs "mem")[(cp + ((k + off : Nat) : Int) + j).toNat]?.getD 0 =
              (((textAt γ cp).drop (k + off)).drop j).headD 0 := by
          intro j hj
          simp only [State.updLocal, hmem', List.drop_drop]
          rw [← htext (k + off + j) (by omega)]; congr 2; omega
        have hnzS : ∀ x ∈ (textAt γ cp).drop (k + off), x ≠ 0 :=
          fun x hx => hnz x (List.mem_of_mem_drop hx)
        wp_step
        wp_step
        refine WpD.seq_ok (digits_loop _ ((textAt γ cp).drop (k + off)) (cp + (k + off : Nat)) base 0 hbase
          (by wp_eval [hcp']) (by wp_eval [hc']) (by wp_eval [hb']) (by wp_eval [hv']) (by wp_eval) (by omega)
          (by simp only [State.updLocal, hmem', hwl]; omega) hSread hnzS) fun τ2 hτ2 => ?_
        obtain ⟨j, t, hj, hτ2, hrest⟩ := hτ2
        generalize hdg : Ip4Model.digits base 0 ((textAt γ cp).drop (k + off)) = dg at hloop hτ2 hrest
        obtain ⟨val', rest'⟩ := dg
        simp only [List.drop_drop] at hrest
        dsimp only at hloop hrest hτ2
        have h2g : τ2.glob = τ.glob := by rw [hτ2]; exact hg'
        have h2go : τ2.loc "go" = 1 := by rw [hτ2]; wp_eval [dgSt, hgo']
        have h2m : τ2.glob.arrs "mem" = writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts := by
          rw [h2g]; exact hmem
        have h2cp : τ2.loc "cp" = cp + (k + off + j : Nat) := by rw [hτ2]; wp_eval [dgSt]; omega
        have h2c : τ2.loc "c" = rest'.headD 0 := by
          rw [hτ2]; wp_eval [dgSt]; rw [List.drop_drop, hrest]
        have h2v : τ2.loc "val" = val' := by rw [hτ2]; wp_eval [dgSt]
        have h2mark : τ2.loc "mark" = γ.vars "heap_top" := by rw [hτ2]; wp_eval [dgSt, hm']
        have h2pa : τ2.loc "parts" = γ.vars "heap_top" := by rw [hτ2]; wp_eval [dgSt, hpa']
        have h2pp : τ2.loc "pp" = γ.vars "heap_top" + parts.length := by rw [hτ2]; wp_eval [dgSt, hpp']
        have h2ad : τ2.loc "addr" = addr := by rw [hτ2]; wp_eval [dgSt, had']
        clear hτ2
        have hkj : k + off + j ≤ (textAt γ cp).length := by
          rw [List.length_drop] at hj; omega
        by_cases h46 : rest'.headD 0 = 46
        · rw [ifPos h46] at hloop
          refine WpD.ite_true (by wp_eval [h2c, h46]) ?_
          by_cases h3 : 3 ≤ parts.length
          · rw [ifPos h3] at hloop
            refine WpD.ite_true_seq (by wp_eval [h2pa, h2pp]; omega) ?_
            wp_step
            wp_step
            refine retv_seq rfl ?_
            have hnone : Ip4Model.ip4Aton (textAt γ cp) = none := by
              simp only [Ip4Model.ip4Aton, hP4, ← hloop]
            simp only [onOk, hnone]
            refine ⟨_, ret_glob τ2 γ _ (by rw [h2g, hV]) (by rw [h2g, hA]) h2mark, trivial,
              writeBlock_agree hh0 (by omega)⟩
          · rw [ifNeg h3] at hloop
            refine WpD.ite_false_seq (by wp_eval [h2pa, h2pp]; omega) ?_
            have hrne : rest' ≠ [] := by intro h; rw [h] at h46; simp at h46
            have hkj1 : k + off + j + 1 ≤ (textAt γ cp).length := by
              rcases Nat.lt_or_ge (k + off + j) (textAt γ cp).length with h | h
              · omega
              · exfalso; apply hrne; rw [← hrest]; exact List.drop_of_length_le h
            wp_step
            refine WpD.store_seq (by wp_value [h2pp]) (by wp_value [h2v]) (by omega)
              (by wp_eval [h2m, hwl]; omega) ?_
            wp_step
            wp_step
            have hsnoc : (writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts).set
                (γ.vars "heap_top" + (parts.length : Int)).toNat val' =
                writeBlock (γ.arrs "mem") (γ.vars "heap_top") (parts ++ [val']) := by
              rw [← writeBlock_snoc (by omega)]; congr 1; omega
            refine WpD.lassign (v := ((textAt γ cp).drop (k + off + j + 1)).headD 0) (by
              have := htl (k + off + j + 1) hkj1
              wp_eval [h2cp, h2m, h2pp, h2v, hsnoc]
              refine ⟨⟨by omega, by rw [writeBlock_length (by simp; omega)]; omega⟩, ?_⟩
              rw [getD_writeBlock_out (by simp; omega) (by omega), ← this]; congr 2; omega) ?_
            refine ⟨parts ++ [val'], k + off + j + 1, by simp; omega, hkj1, ?_, ?_, ?_, rfl, ?_⟩
            · simp only [State.updLocal, State.updArr]; rw [h2g]; exact hV
            · simp only [State.updLocal, State.updArr, h2g, hA, Lib.upd_upd_same, Lib.upd_same, h2pp, h2v, hsnoc]
            · wp_eval [h2cp]; omega
            · wp_eval [h2mark, h2pa, h2pp, h2ad, h2go]
              refine ⟨by simp; omega, ?_⟩
              have hrt : (textAt γ cp).drop (k + off + j + 1) = rest'.tail := by
                rw [← List.drop_drop, hrest, List.drop_one]
              rw [hrt, hP4, ← hloop]
              congr 1
              simp only [List.length_append, List.length_cons, List.length_nil]; omega
        · rw [ifNeg h46] at hloop
          refine WpD.ite_false (by wp_eval [h2c]; exact h46) ?_
          refine WpD.lassign rfl ?_
          refine ⟨parts, k + off + j, hp3, hkj, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [State.updLocal]; rw [h2g]; exact hV
          · simp only [State.updLocal]; rw [h2g]; exact hA
          · wp_eval [h2cp]
          · wp_eval [h2c, hrest]
          · wp_eval [h2mark, h2pa, h2pp, h2ad, h2v]
            rw [hP4, ← hloop, hrest]
    · -- not a digit: `return 0`
      have hD' := hD
      simp only [isDigitB, inRangeB, norm_eq, Bool.and_eq_true, decide_eq_true_eq] at hD'
      refine WpD.ite_true_seq (by wp_eval [hc]; guard_omega) ?_
      wp_step
      wp_step
      refine retv_seq rfl ?_
      have hnone : Ip4Model.ip4Aton (textAt γ cp) = none := by
        have hD0 : isDigitB (R.headD 0) = false := by simpa using hD
        have : Ip4Model.part R = none := by simp only [Ip4Model.part, hD0]; rfl
        rw [this] at hloop
        simp only [Ip4Model.ip4Aton, hP4, ← hloop]
      simp only [onOk, hnone]
      exact ⟨_, ret_glob τ γ _ hV hA hmark, trivial, writeBlock_agree hh0 (by omega)⟩
  case exit =>
    rintro τ ⟨parts, k, hp3, hk, hV, hA, hcp, hc, hmark, hparts, hpp, haddr, hI⟩ hg
    have hI' : τ.loc "go" = 0 ∧ Ip4Model.partsLoop 4 [] (textAt γ cp) =
        some (parts, τ.loc "val", (textAt γ cp).drop k) := by
      rcases hI with ⟨h1, _⟩ | h
      · wp_eval [h1] at hg
      · exact h
    clear hI
    obtain ⟨hgo, hloop⟩ := hI'
    have hmem : τ.glob.arrs "mem" = writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts := by
      rw [hA]; simp [upd]
    have hwl : (writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts).length = (γ.arrs "mem").length :=
      writeBlock_length (by omega)
    generalize hR : (textAt γ cp).drop k = R at hc hloop
    generalize hv : τ.loc "val" = val at hloop
    have hat : Ip4Model.ip4Aton (textAt γ cp) =
        if R.headD 0 ≠ 0 ∧ isSpaceB (R.headD 0) = false then none else Ip4Model.concoct parts val := by
      simp only [Ip4Model.ip4Aton, hloop]
    by_cases htr : R.headD 0 ≠ 0 ∧ isSpaceB (R.headD 0) = false
    · rw [ifPos htr] at hat
      have htr' := htr
      simp only [isSpaceB, Bool.or_eq_false_iff, decide_eq_false_iff_not] at htr'
      refine WpD.ite_true_seq (by wp_eval [hc]; guard_omega) ?_
      wp_step
      wp_step
      refine retv_seq rfl ?_
      simp only [onOk, hat]
      exact ⟨_, ret_glob τ γ _ hV hA hmark, trivial, writeBlock_agree hh0 (by omega)⟩
    · rw [ifNeg htr] at hat
      have htr' : R.headD 0 = 0 ∨ isSpaceB (R.headD 0) = true := by
        by_cases h0 : R.headD 0 = 0
        · exact Or.inl h0
        · right; exact Classical.byContradiction fun hs => htr ⟨h0, by simpa using hs⟩
      simp only [isSpaceB, Bool.or_eq_true, decide_eq_true_eq] at htr'
      refine WpD.ite_false_seq (by
        wp_eval [hc]; generalize R.headD 0 = c0 at htr' ⊢
        rcases htr' with rfl | ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> simp) ?_
      wp_step
      refine WpD.seq (fun τ' => ∃ v2, Ip4Model.ip4Aton (textAt γ cp) = some v2 ∧ τ'.glob = τ.glob ∧
        τ'.loc "val" = v2 ∧ τ'.loc "addr" = addr ∧ τ'.loc "mark" = γ.vars "heap_top") ?_ ?_
      · have hr : ∀ i : Nat, i < parts.length →
            (writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts)[(γ.vars "heap_top" + i).toNat]?.getD 0 =
              parts[i]?.getD 0 := fun i hi => getD_writeBlock_at hh0 (by omega) i hi
        have hr0 : 0 < parts.length →
            (writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts)[(γ.vars "heap_top").toNat]?.getD 0 =
              parts[0]?.getD 0 := fun hi => by
          have := hr 0 hi; rwa [show γ.vars "heap_top" + ((0 : Nat) : Int) = γ.vars "heap_top" by omega] at this
        have hr1 : 1 < parts.length →
            (writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts)[(γ.vars "heap_top" + 1).toNat]?.getD 0 =
              parts[1]?.getD 0 := fun hi => hr 1 hi
        have hr2 : 2 < parts.length →
            (writeBlock (γ.arrs "mem") (γ.vars "heap_top") parts)[(γ.vars "heap_top" + 2).toNat]?.getD 0 =
              parts[2]?.getD 0 := fun hi => hr 2 hi
        wp_step
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _⟩⟩⟩⟩
        · -- one part
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_true (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.skip ⟨val, by simpa [Ip4Model.concoct] using hat, rfl, by wp_eval [hv], by wp_eval [haddr],
            by wp_eval [hmark]⟩
        · -- two parts
          simp only [List.length_cons, List.length_nil] at hr0 hr1 hr2
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_true (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          have e0 := hr0 (by simp)
          simp only [Ip4Model.concoct, List.length_cons, List.length_nil, rel_ult, decide_eq_true_eq,
            List.getD_cons_zero, Int.reducePow, Int.reduceMod] at hat
          by_cases b1 : 16777215 < val % 4294967296
          · refine WpD.ite_true_seq (by wp_eval [hv]; omega) ?_
            wp_step
            wp_step
            refine retv_seq rfl ?_
            ret0_close (show Ip4Model.ip4Aton (textAt γ cp) = none by rw [hat, ifPos b1])
          · refine WpD.ite_false_seq (by wp_eval [hv]; omega) ?_
            wp_step
            by_cases b2 : 255 < p0 % 4294967296
            · refine WpD.ite_true_seq (by wp_eval [hparts, hmem, hwl, e0]; omega) ?_
              wp_step
              wp_step
              refine retv_seq rfl ?_
              ret0_close (show Ip4Model.ip4Aton (textAt γ cp) = none by rw [hat, ifNeg b1, ifPos b2])
            · refine WpD.ite_false_seq (by wp_eval [hparts, hmem, hwl, e0]; omega) ?_
              wp_step
              refine WpD.lassign (v := BV.binaryTotal 32 BvBinOp.or val (BV.binaryTotal 32 BvBinOp.shl p0 24))
                (by wp_eval [hparts, hmem, hwl, e0, hv, bt_or, bt_shl]; omega) ?_
              exact ⟨_, by rw [hat, ifNeg b1, ifNeg b2], rfl, by wp_eval, by wp_eval [haddr], by wp_eval [hmark]⟩
        · -- three parts
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_true (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          have e0 := hr0 (by simp)
          have e1 := hr1 (by simp)
          simp only [Ip4Model.concoct, List.length_cons, List.length_nil, rel_ult, decide_eq_true_eq,
            List.getD_cons_zero, List.getD_cons_succ, Int.reducePow, Int.reduceMod, Bool.or_eq_true] at hat
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at e0 e1
          by_cases b1 : 65535 < val % 4294967296
          · refine WpD.ite_true_seq (by wp_eval [hv]; omega) ?_
            wp_step
            wp_step
            refine retv_seq rfl ?_
            ret0_close (show Ip4Model.ip4Aton (textAt γ cp) = none by rw [hat, ifPos b1])
          · refine WpD.ite_false_seq (by wp_eval [hv]; omega) ?_
            wp_step
            by_cases b2 : 255 < p0 % 4294967296 ∨ 255 < p1 % 4294967296
            · refine WpD.ite_true_seq (by wp_eval [hparts, hmem, hwl, e0, e1]; omega) ?_
              wp_step
              wp_step
              refine retv_seq rfl ?_
              ret0_close (show Ip4Model.ip4Aton (textAt γ cp) = none by rw [hat, ifNeg b1, ifPos b2])
            · refine WpD.ite_false_seq (by wp_eval [hparts, hmem, hwl, e0, e1]; omega) ?_
              wp_step
              refine WpD.lassign (v := BV.binaryTotal 32 BvBinOp.or val (BV.binaryTotal 32 BvBinOp.or
                (BV.binaryTotal 32 BvBinOp.shl p0 24) (BV.binaryTotal 32 BvBinOp.shl p1 16)))
                (by wp_eval [hparts, hmem, hwl, e0, e1, hv, bt_or, bt_shl]; omega) ?_
              exact ⟨_, by rw [hat, ifNeg b1, ifNeg b2], rfl, by wp_eval, by wp_eval [haddr], by wp_eval [hmark]⟩
        · -- four parts
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_false (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          refine WpD.ite_true (by wp_eval [hpp, hparts]; simp only [List.length_cons, List.length_nil]; omega) ?_
          have e0 := hr0 (by simp)
          have e1 := hr1 (by simp)
          have e2 := hr2 (by simp)
          simp only [Ip4Model.concoct, List.length_cons, List.length_nil, rel_ult, decide_eq_true_eq,
            List.getD_cons_zero, List.getD_cons_succ, Int.reducePow, Int.reduceMod, Bool.or_eq_true] at hat
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at e0 e1 e2
          by_cases b1 : 255 < val % 4294967296
          · refine WpD.ite_true_seq (by wp_eval [hv]; omega) ?_
            wp_step
            wp_step
            refine retv_seq rfl ?_
            ret0_close (show Ip4Model.ip4Aton (textAt γ cp) = none by rw [hat, ifPos b1])
          · refine WpD.ite_false_seq (by wp_eval [hv]; omega) ?_
            wp_step
            by_cases b2 : (255 < p0 % 4294967296 ∨ 255 < p1 % 4294967296) ∨ 255 < p2 % 4294967296
            · refine WpD.ite_true_seq (by wp_eval [hparts, hmem, hwl, e0, e1, e2]; omega) ?_
              wp_step
              wp_step
              refine retv_seq rfl ?_
              ret0_close (show Ip4Model.ip4Aton (textAt γ cp) = none by rw [hat, ifNeg b1, ifPos b2])
            · refine WpD.ite_false_seq (by wp_eval [hparts, hmem, hwl, e0, e1, e2]; omega) ?_
              wp_step
              refine WpD.lassign (v := BV.binaryTotal 32 BvBinOp.or val (BV.binaryTotal 32 BvBinOp.or
                (BV.binaryTotal 32 BvBinOp.or (BV.binaryTotal 32 BvBinOp.shl p0 24)
                  (BV.binaryTotal 32 BvBinOp.shl p1 16)) (BV.binaryTotal 32 BvBinOp.shl p2 8)))
                (by wp_eval [hparts, hmem, hwl, e0, e1, e2, hv, bt_or, bt_shl]; omega) ?_
              exact ⟨_, by rw [hat, ifNeg b1, ifNeg b2], rfl, by wp_eval, by wp_eval [haddr], by wp_eval [hmark]⟩
        · simp at hp3
      · rintro τ' ⟨v2, hv2, hg', hval', had', hm'⟩
        refine WpD.ite_true_seq (by wp_eval [had']; omega) ?_
        wp_call
        case pre => trivial
        case post =>
        rintro v γ' ⟨rfl, rfl⟩
        refine WpD.store_seq (by wp_value [had']) (by wp_value) (by omega)
          (by rw [hg', hmem, hwl]; simp only [Int.toNat_lt (show 0 ≤ addr by omega)]; omega) ?_
        wp_steps
        simp only [hv2]
        refine ⟨_, ?_, trivial, agree_set (P := parts) hh0 (by omega) (by omega) hah⟩
        simp only [State.updLocal, State.updArr, State.updGVar, hg', hV, hA, hm', hval', Lib.upd_upd_same,
          Lib.upd_same, hmem, Lib.upd_eta, withMemory, Globals.putArr]
        have hmk : upd τ'.loc "h" (htonl v2) "mark" = γ.vars "heap_top" := by simp [upd, hm']
        rw [hmk, Lib.upd_eta]

theorem lwip_ip4addr_aton_ok :
    LHL.WP.ProcWp (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable) Lwip.IntermediateSpecs.Ip4Aton.contract Lwip.Specs.library.table "ip4addr_aton" :=
  ip4Aton_wp
