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

theorem bmod32 {x : Int} (h0 : -2147483648 ≤ x) (h : x < 2147483648) : x.bmod (2 ^ 32) = x := by
  rw [Int.bmod_def]; split <;> omega

theorem decimal_text {b : Int} (lo : 0 ≤ b) (hi : b < 256) :
    (Ip4Model.decimal b).length ≤ 3 ∧ ∀ c ∈ Ip4Model.decimal b, 48 ≤ c ∧ c ≤ 57 := by
  unfold Ip4Model.decimal
  split
  · exact ⟨by simp, fun c hc => by simp at hc; omega⟩
  · split
    · exact ⟨by simp, fun c hc => by simp at hc; omega⟩
    · exact ⟨by simp, fun c hc => by simp at hc; omega⟩

theorem ip4Text_text (word : Int) :
    (Ip4Model.ip4Text word).length ≤ 15 ∧
      ∀ c ∈ Ip4Model.ip4Text word, (48 ≤ c ∧ c ≤ 57) ∨ c = 46 := by
  have h0 := (decimal_text (b := word % 256) (by omega) (by omega)).1
  have h1 := (decimal_text (b := word / 256 % 256) (by omega) (by omega)).1
  have h2 := (decimal_text (b := word / 65536 % 256) (by omega) (by omega)).1
  have h3 := (decimal_text (b := word / 16777216 % 256) (by omega) (by omega)).1
  have hlen : (Ip4Model.dotted word).length ≤ 16 := by
    simp only [Ip4Model.dotted, wordBytes, List.flatMap_cons, List.flatMap_nil,
      List.length_append, List.length_cons, List.length_nil]
    omega
  have hmem : ∀ c ∈ Ip4Model.dotted word, (48 ≤ c ∧ c ≤ 57) ∨ c = 46 := by
    intro c hc
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
    have range : 0 ≤ b ∧ b < 256 := by
      simp only [wordBytes, List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl ((decimal_text range.1 range.2).2 c hc)
    · exact Or.inr (List.mem_singleton.mp hc)
  refine ⟨?_, fun c hc => hmem c (List.dropLast_subset _ hc)⟩
  unfold Ip4Model.ip4Text
  rw [List.length_dropLast]
  omega

theorem retv_seq {F : ProcTable} {Γ : Contracts} {e : Expr} {c : Cmd} {Q : Exit → Prop} {σ : State}
    {v : Int} (h : evalExpr e σ = .ok v) (hq : Q (.ret (some v) σ)) : WpD F Γ (.seq (.retv e) c) Q σ :=
  WpD.seq (fun _ => False) (WpD.retv h hq) (fun _ h => h.elim)

theorem region_getD (γ : GlobalState) (addr : Int) (k : Nat) (hk : k < 4) (ha : 0 ≤ addr)
    (hl : addr + 4 ≤ (γ.arrs "mem").length) :
    (region γ addr IP6_ADDR_CELLS).getD k 0 = (γ.arrs "mem")[(addr + k).toNat]?.getD 0 := by
  simp only [region, memory, IP6_ADDR_CELLS, List.getD_eq_getElem?_getD, Lib.getD_take,
    ifPos (show k < Int.toNat 4 by simp; omega), Lib.getD_drop]
  congr 2; omega

theorem header_region (γ : GlobalState) (himg : (γ.arrs "mem").take StaticMemory.image.length = StaticMemory.image) :
    (region γ 1 8).map (BV.norm 8) = StaticMemory.ip4MappedHeader := by
  have h9 : (γ.arrs "mem").take 9 = [0, 58, 58, 70, 70, 70, 70, 58, 0] := himg
  have : region γ 1 8 = [58, 58, 70, 70, 70, 70, 58, 0] := by
    simp only [region, memory, show Int.toNat 1 = 1 from rfl, show Int.toNat 8 = 8 from rfl]
    rw [show (List.drop 1 (γ.arrs "mem")).take 8 = ((γ.arrs "mem").take 9).drop 1 by
      rw [List.drop_take]]
    rw [h9]; rfl
  rw [this]; decide

theorem mapped_agree {C M P X : List Int} {buf h x : Int} (hP : P.length = 7)
    (hC : AgreeBelow C (writeBlock ((writeBlock M buf (P ++ [0])).set h.toNat x) (buf + 7) X) (h + 1))
    (hb : 0 ≤ buf) (hfit : buf + 7 + X.length ≤ h) (hhM : h < M.length) (hX : 1 ≤ X.length) :
    AgreeBelow C (writeBlock M buf (P ++ X)) h := by
  have l0 : (writeBlock M buf (P ++ [0])).length = M.length := writeBlock_length (by simp; omega)
  have l1 : ((writeBlock M buf (P ++ [0])).set h.toNat x).length = M.length := by
    rw [List.length_set, l0]
  refine ⟨by rw [hC.1, writeBlock_length (by rw [l1]; omega), l1, writeBlock_length (by simp; omega)],
    fun a ha => ?_⟩
  have := hC.2 a (by omega)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at this ⊢
  rw [this, getD_writeBlock (by rw [l1]; omega), getD_writeBlock (by simp; omega)]
  simp only [List.length_append, Lib.getD_append]
  have e : (buf + 7).toNat = buf.toNat + 7 := by omega
  rw [e]
  by_cases h1 : buf.toNat + 7 ≤ a ∧ a < buf.toNat + 7 + X.length
  · rw [ifPos h1, ifPos (show buf.toNat ≤ a ∧ a < buf.toNat + (P.length + X.length) by omega),
      ifNeg (show ¬ (a - buf.toNat < P.length) by omega), hP, Nat.sub_sub]
  · rw [ifNeg h1, Lib.getD_set_ne (by omega), getD_writeBlock (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, Lib.getD_append]
    by_cases h2 : buf.toNat ≤ a ∧ a < buf.toNat + P.length
    · rw [ifPos (show buf.toNat ≤ a ∧ a < buf.toNat + (P.length + (0 + 1)) by omega),
        ifPos (show buf.toNat ≤ a ∧ a < buf.toNat + (P.length + X.length) by omega),
        ifPos (show a - buf.toNat < P.length by omega), ifPos (show a - buf.toNat < P.length by omega)]
    · have h3 : ¬ (buf.toNat ≤ a ∧ a < buf.toNat + (P.length + (0 + 1))) := by omega
      have h4 : ¬ (buf.toNat ≤ a ∧ a < buf.toNat + (P.length + X.length)) := by omega
      rw [ifNeg h3, ifNeg h4]

theorem put_cell {F : ProcTable} {Γ : Contracts} (σ : State) (E : Expr) (c : Int) (out M : List Int)
    (buf : Int) (rest : Cmd) (Q : Exit → Prop)
    (hE : evalExpr E σ = .ok c) (hbuf : σ.loc "buf" = buf) (hi : σ.loc "i" = out.length)
    (hmem : σ.glob.arrs "mem" = writeBlock M buf out) (hb : 0 ≤ buf)
    (hfit : buf.toNat + out.length + 1 ≤ M.length)
    (k : ∀ τ : State, τ.glob.vars = σ.glob.vars →
      τ.glob.arrs = upd σ.glob.arrs "mem" (writeBlock M buf (out ++ [c])) →
      τ.loc "i" = out.length + 1 → (∀ y, y ≠ "i" → τ.loc y = σ.loc y) → WpD F Γ rest Q τ) :
    WpD F Γ ("mem"⟦V "buf" + V "i"⟧ ::= E ;; "i" ::= V "i" + 1 ;; rest) Q σ := by
  have hl : (writeBlock M buf out).length = M.length := writeBlock_length (by omega)
  refine WpD.store_seq (by wp_value [hbuf, hi]) hE (by omega) (by wp_eval [hmem, hl]; omega) ?_
  refine WpD.lassign_seq rfl (k _ rfl ?_ ?_ ?_)
  · simp only [State.updLocal, State.updArr, hmem]
    rw [show (buf + (out.length : Int)).toNat = buf.toNat + out.length by omega, writeBlock_snoc (by omega)]
  · wp_eval [hi]
  · intro y hy; simp [State.updLocal, State.updArr, upd, hy]

theorem xchar_lt (x : Int) (h0 : 0 ≤ x) (h1 : x < 10) : Ip6Model.xchar x = 48 + x := by
  simp [Ip6Model.xchar, h1]

theorem xchar_ge (x : Int) (h1 : ¬ x < 10) : Ip6Model.xchar x = 55 + x := by
  simp [Ip6Model.xchar, h1]

theorem put_nibble {F : ProcTable} {Γ : Contracts} (σ : State) (E : Expr) (x : Int) (out M : List Int)
    (buf : Int) (rest : Cmd) (Q : Exit → Prop)
    (hE : evalExpr E σ = .ok x) (hx : 0 ≤ x ∧ x < 16) (hbuf : σ.loc "buf" = buf)
    (hi : σ.loc "i" = out.length) (hmem : σ.glob.arrs "mem" = writeBlock M buf out) (hb : 0 ≤ buf)
    (hfit : buf.toNat + out.length + 1 ≤ M.length)
    (k : ∀ τ : State, τ.glob.vars = σ.glob.vars →
      τ.glob.arrs = upd σ.glob.arrs "mem" (writeBlock M buf (out ++ [Ip6Model.xchar x])) →
      τ.loc "i" = out.length + 1 → (∀ y, y ≠ "i" → τ.loc y = σ.loc y) → WpD F Γ rest Q τ) :
    WpD F Γ ((IF (BV.ult 32 E 10) ("mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 E))
        ("mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 E) 10)) ;;
      "i" ::= V "i" + 1) ;; rest) Q σ := by
  refine WpD.seq_assoc ?_
  by_cases h10 : x < 10
  · refine WpD.ite_true_seq (by wp_eval [hE]; omega) ?_
    exact put_cell σ _ _ out M buf rest Q (by wp_eval [hE]; rw [xchar_lt x hx.1 h10]; omega) hbuf hi hmem hb hfit k
  · refine WpD.ite_false_seq (by wp_eval [hE]; omega) ?_
    exact put_cell σ _ _ out M buf rest Q (by wp_eval [hE]; rw [xchar_ge x h10]; omega) hbuf hi hmem hb hfit k

theorem and_nib (m k : Nat) : m &&& ((2 ^ 4 - 1) * 2 ^ k) = m / 2 ^ k % 2 ^ 4 * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : k ≤ i
  · simp [h, Bool.and_comm]
  · simp [h]

theorem band_nib (v : Int) (hv : 0 ≤ v ∧ v < 65536) (k : Nat) (hk : k ≤ 12) :
    (((v % 2 ^ 32).toNat &&& ((2 ^ 4 - 1) * 2 ^ k) : Nat) : Int) = v / 2 ^ k % 16 * 2 ^ k := by
  rw [and_nib]
  have hv' : v % 2 ^ 32 = v := Int.emod_eq_of_lt hv.1 (by omega)
  rw [hv']
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hv.1
  simp only [Int.toNat_natCast]
  push_cast
  rfl

def printBlockCmd : Cmd :=
  WHEN (BV.ult 32 0 (V "current_block_index")) (
    "mem"⟦V "buf" + V "i"⟧ ::= 58 ;;
    "i" ::= V "i" + 1 ;;
    WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
  IF (BV.band 32 (V "current_block_value") 61440 ==? 0) (
    "zero_flag" ::= BV.lit 8 1) (
    (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12) 10) (
       "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12))) (
       "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12)) 10)) ;;
     "i" ::= V "i" + 1) ;;
    "zero_flag" ::= BV.lit 8 0 ;;
    WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
  IF (BV.band 32 (V "current_block_value") 3840 ==? 0 &&? V "zero_flag" !=? 0) (
    SKIP) (
    (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 3840) 8) 10) (
       "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 3840) 8))) (
       "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 3840) 8)) 10)) ;;
     "i" ::= V "i" + 1) ;;
    "zero_flag" ::= BV.lit 8 0 ;;
    WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
  IF (BV.band 32 (V "current_block_value") 240 ==? 0 &&? V "zero_flag" !=? 0) (
    SKIP) (
    (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 240) 4) 10) (
       "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 240) 4))) (
       "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 240) 4)) 10)) ;;
     "i" ::= V "i" + 1) ;;
    "zero_flag" ::= BV.lit 8 0 ;;
    WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
  (IF (BV.ult 32 (BV.band 32 (V "current_block_value") 15) 10) (
     "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.band 32 (V "current_block_value") 15))) (
     "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.band 32 (V "current_block_value") 15)) 10)) ;;
   "i" ::= V "i" + 1) ;;
  WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)

def blockText (j : Nat) (v : Int) : List Int := (if 0 < j then [58] else []) ++ Ip6Model.hexDigits v

/-- The facts a printing step keeps: globals but `mem`, and every local but `i` and `zero_flag`. -/
def Printed (σ τ : State) (M : List Int) (buf : Int) (out : List Int) : Prop :=
  τ.glob.vars = σ.glob.vars ∧ τ.glob.arrs = upd σ.glob.arrs "mem" (writeBlock M buf out) ∧
    τ.loc "i" = out.length ∧ ∀ y, y ≠ "i" → y ≠ "zero_flag" → τ.loc y = σ.loc y

theorem room_ok {F : ProcTable} {Γ : Contracts} (σ : State) (n : Int) (c : Cmd) (Q : Exit → Prop)
    (hi : σ.loc "i" = n) (hbl : 46 ≤ σ.loc "buflen" ∧ σ.loc "buflen" < 2147483648) (hn : 0 ≤ n ∧ n < 46)
    (h : WpD F Γ c Q σ) : WpD F Γ (WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0) ;; c) Q σ := by
  refine WpD.ite_false_seq (by
    wp_eval [hi, bmod32 (x := σ.loc "buflen") (by omega) (by omega), bmod32 (x := n) (by omega) (by omega)]
    omega) ?_
  exact WpD.skip_seq h

structure PEnv (σ0 : State) (M : List Int) (buf : Int) : Prop where
  hbuf : σ0.loc "buf" = buf
  hb : 0 ≤ buf
  hfit : buf.toNat + 46 ≤ M.length
  hbl : 46 ≤ σ0.loc "buflen" ∧ σ0.loc "buflen" < 2147483648

theorem printed_put {σ0 σ τ : State} {M : List Int} {buf : Int} {o : List Int} {c : Int}
    (hP : Printed σ0 σ M buf o) (h1 : τ.glob.vars = σ.glob.vars)
    (h2 : τ.glob.arrs = upd σ.glob.arrs "mem" (writeBlock M buf (o ++ [c])))
    (h3 : τ.loc "i" = o.length + 1) (h4 : ∀ y, y ≠ "i" → τ.loc y = σ.loc y) :
    Printed σ0 τ M buf (o ++ [c]) := by
  obtain ⟨p1, p2, -, p4⟩ := hP
  refine ⟨h1.trans p1, by rw [h2, p2, Lib.upd_upd_same], by simp [h3], fun y hy hz => ?_⟩
  rw [h4 y hy, p4 y hy hz]

theorem printed_zf {σ0 σ : State} {M : List Int} {buf : Int} {o : List Int} (z : Int)
    (hP : Printed σ0 σ M buf o) : Printed σ0 (σ.updLocal "zero_flag" z) M buf o := by
  obtain ⟨p1, p2, p3, p4⟩ := hP
  refine ⟨p1, p2, by simp [State.updLocal, upd, p3], fun y hy hz => ?_⟩
  simp [State.updLocal, upd, hz, p4 y hy hz]

theorem printed_buf {σ0 σ : State} {M : List Int} {buf : Int} {o : List Int}
    (hP : Printed σ0 σ M buf o) (E : PEnv σ0 M buf) : σ.loc "buf" = buf ∧
    σ.glob.arrs "mem" = writeBlock M buf o ∧ σ.loc "buflen" = σ0.loc "buflen" := by
  obtain ⟨-, p2, -, p4⟩ := hP
  exact ⟨by rw [p4 _ (by decide) (by decide), E.hbuf], by rw [p2]; simp [upd],
    p4 _ (by decide) (by decide)⟩

theorem room_step {F : ProcTable} {Γ : Contracts} {σ0 σ : State} {M : List Int} {buf : Int}
    {o : List Int} {c : Cmd} {Q : Exit → Prop} (E : PEnv σ0 M buf) (hP : Printed σ0 σ M buf o)
    (ho : o.length < 46) (h : WpD F Γ c Q σ) :
    WpD F Γ (WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0) ;; c) Q σ := by
  have hb := (printed_buf hP E).2.2
  exact room_ok σ o.length c Q hP.2.2.1 ⟨by rw [hb]; exact E.hbl.1, by rw [hb]; exact E.hbl.2⟩
    (by omega) h

/-- A nibble printed, `zero_flag` cleared, the room checked. -/
theorem nib_put {F : ProcTable} {Γ : Contracts} {σ0 σ : State} {M : List Int} {buf : Int}
    {o : List Int} (X : Expr) (x : Int) (rest : Cmd) (Q : Exit → Prop) (E : PEnv σ0 M buf)
    (hP : Printed σ0 σ M buf o) (hX : evalExpr X σ = .ok x) (hx : 0 ≤ x ∧ x < 16)
    (ho : o.length < 44)
    (k : ∀ τ, Printed σ0 τ M buf (o ++ [Ip6Model.xchar x]) → τ.loc "zero_flag" = 0 → WpD F Γ rest Q τ) :
    WpD F Γ (((IF (BV.ult 32 X 10) ("mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 X))
        ("mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 X) 10)) ;;
      "i" ::= V "i" + 1) ;; "zero_flag" ::= BV.lit 8 0 ;;
      WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;; rest) Q σ := by
  obtain ⟨hbuf, hmem, -⟩ := printed_buf hP E
  refine WpD.seq_assoc ?_
  refine put_nibble σ X x o M buf _ Q hX hx hbuf hP.2.2.1 hmem E.hb (by have := E.hfit; omega) ?_
  intro τ h1 h2 h3 h4
  have hP1 := printed_put hP h1 h2 h3 h4
  refine WpD.seq_assoc ?_
  refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
  have hP2 := printed_zf 0 hP1
  exact room_step E hP2 (by simp; omega) (k _ hP2 (by simp [State.updLocal, upd]))

/-- The first nibble, `& 0xf000`. -/
theorem nib3 {F : ProcTable} {Γ : Contracts} {σ0 σ : State} {M : List Int} {buf : Int}
    {o : List Int} (v : Int) (rest : Cmd) (Q : Exit → Prop) (E : PEnv σ0 M buf)
    (hP : Printed σ0 σ M buf o) (hv : σ.loc "current_block_value" = v) (hvr : 0 ≤ v ∧ v < 65536)
    (ho : o.length < 44)
    (k : ∀ τ, Printed σ0 τ M buf (o ++ (if v < 4096 then [] else [Ip6Model.xchar (v / 4096 % 16)])) →
      (τ.loc "zero_flag" = 0 ∨ τ.loc "zero_flag" = 1) → (τ.loc "zero_flag" = 1 ↔ v < 4096) →
      τ.loc "current_block_value" = v → WpD F Γ rest Q τ) :
    WpD F Γ (IF (BV.band 32 (V "current_block_value") 61440 ==? 0) (
        "zero_flag" ::= BV.lit 8 1) (
        (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12) 10) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12))) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12)) 10)) ;;
         "i" ::= V "i" + 1) ;;
        "zero_flag" ::= BV.lit 8 0 ;;
        WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;; rest) Q σ := by
  have hn : (((v % 4294967296).toNat &&& 61440 : Nat) : Int) = v / 4096 % 16 * 4096 := by
    have := band_nib v hvr 12 (by omega); simpa using this
  by_cases h : v < 4096
  · refine WpD.ite_true_seq (by wp_eval [hv, hn]; omega) ?_
    refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
    refine k _ ?_ (by simp [State.updLocal, upd]) (by simp [State.updLocal, upd, h]) (by simp [State.updLocal, upd, hv])
    simpa [h] using printed_zf 1 hP
  · refine WpD.ite_false_seq (by wp_eval [hv, hn]; omega) ?_
    refine nib_put _ (v / 4096 % 16) rest Q E hP (by wp_eval [hv, hn]; omega) (by omega) ho ?_
    intro τ h1 h2
    have hcv : τ.loc "current_block_value" = v := by
      rw [h1.2.2.2 _ (by decide) (by decide), ← hv, hP.2.2.2 _ (by decide) (by decide)]
    exact k τ (by simpa [h] using h1) (Or.inl h2) (by simp [h2, h]) hcv

/-- A middle nibble, `& mask`, skipped while `zero_flag` and the nibble is zero. -/
theorem nibMid {F : ProcTable} {Γ : Contracts} {σ0 σ : State} {M : List Int} {buf : Int}
    {o : List Int} (B X : Expr) (v d : Int) (rest : Cmd) (Q : Exit → Prop) (E : PEnv σ0 M buf)
    (hP : Printed σ0 σ M buf o) (hv : σ.loc "current_block_value" = v)
    (hB : evalExpr B σ = .ok (v / d % 16 * d)) (hX : evalExpr X σ = .ok (v / d % 16))
    (hd : 0 < d) (hvr : 0 ≤ v) (hz : σ.loc "zero_flag" = 0 ∨ σ.loc "zero_flag" = 1)
    (hzv : σ.loc "zero_flag" = 1 ↔ v < 16 * d) (ho : o.length < 44)
    (k : ∀ τ, Printed σ0 τ M buf (o ++ (if v < d then [] else [Ip6Model.xchar (v / d % 16)])) →
      (τ.loc "zero_flag" = 0 ∨ τ.loc "zero_flag" = 1) → (τ.loc "zero_flag" = 1 ↔ v < d) →
      τ.loc "current_block_value" = v → WpD F Γ rest Q τ) :
    WpD F Γ (IF (B ==? 0 &&? V "zero_flag" !=? 0) SKIP (
        (IF (BV.ult 32 X 10) ("mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 X))
           ("mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 X) 10)) ;;
         "i" ::= V "i" + 1) ;;
        "zero_flag" ::= BV.lit 8 0 ;;
        WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;; rest) Q σ := by
  have hq : 0 ≤ v / d % 16 ∧ v / d % 16 < 16 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hdiv : v < d ↔ v / d = 0 := by
    constructor
    · intro h; exact Int.ediv_eq_zero_of_lt hvr h
    · intro h; have := Int.lt_ediv_add_one_mul_self v hd; rw [h] at this; omega
  have hdiv16 : v < 16 * d ↔ v / d < 16 := by
    constructor
    · intro h; exact Int.ediv_lt_of_lt_mul hd (by omega)
    · intro h; have := Int.lt_ediv_add_one_mul_self v hd; have : v / d + 1 ≤ 16 := h
      have := Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hd); rw [Int.mul_comm 16 d] at *; omega
  by_cases h : v < d
  · have h0 : v / d = 0 := hdiv.1 h
    have hz1 : σ.loc "zero_flag" = 1 := hzv.2 (by omega)
    refine WpD.ite_true_seq (by wp_eval [hB, hz1, h0, Int.zero_mul]) ?_
    refine WpD.skip_seq (k σ (by simpa [h] using hP) (Or.inr hz1) (by simp [hz1, h]) hv)
  · refine WpD.ite_false_seq (by
      wp_eval [hB]
      rcases hz with hz | hz
      · by_cases e : v / d % 16 * d = 0
        · exact Or.inr ⟨e, hz⟩
        · exact Or.inl e
      · have := hdiv16.1 (hzv.1 hz)
        have : v / d ≠ 0 := fun e => h (hdiv.2 e)
        have : 0 ≤ v / d := Int.ediv_nonneg hvr (Int.le_of_lt hd)
        refine Or.inl fun e => ?_
        rcases Int.mul_eq_zero.1 e with e | e <;> omega) ?_
    refine nib_put X (v / d % 16) rest Q E hP hX hq ho ?_
    intro τ h1 h2
    have hcv : τ.loc "current_block_value" = v := by
      rw [h1.2.2.2 _ (by decide) (by decide), ← hv, hP.2.2.2 _ (by decide) (by decide)]
    exact k τ (by simpa [h] using h1) (Or.inl h2) (by simp [h2, h]) hcv

theorem print_block {F : ProcTable} {Γ : Contracts} {σ0 : State} {M : List Int} {buf : Int}
    {o : List Int} (j : Nat) (v : Int) (rest : Cmd) (Q : Exit → Prop) (E : PEnv σ0 M buf)
    (hP : Printed σ0 σ0 M buf o) (hj : σ0.loc "current_block_index" = j) (hj8 : j < 8)
    (hv : σ0.loc "current_block_value" = v) (hvr : 0 ≤ v ∧ v < 65536) (ho : o.length ≤ 35)
    (k : ∀ τ, Printed σ0 τ M buf (o ++ blockText j v) → WpD F Γ rest Q τ) :
    WpD F Γ (printBlockCmd ;; rest) Q σ0 := by
  have n12 : (((v % 4294967296).toNat &&& 61440 : Nat) : Int) = v / 4096 % 16 * 4096 := by
    have := band_nib v hvr 12 (by omega); simpa using this
  have n8 : (((v % 4294967296).toNat &&& 3840 : Nat) : Int) = v / 256 % 16 * 256 := by
    have := band_nib v hvr 8 (by omega); simpa using this
  have n4 : (((v % 4294967296).toNat &&& 240 : Nat) : Int) = v / 16 % 16 * 16 := by
    have := band_nib v hvr 4 (by omega); simpa using this
  have n0 : (((v % 4294967296).toNat &&& 15 : Nat) : Int) = v % 16 := by
    have := band_nib v hvr 0 (by omega); simpa using this
  -- the digits from a state after the colon
  have digits : ∀ (σ : State) (o1 : List Int), Printed σ0 σ M buf o1 → o1.length ≤ 36 →
      σ.loc "current_block_value" = v →
      (∀ τ, Printed σ0 τ M buf (o1 ++ Ip6Model.hexDigits v) → WpD F Γ rest Q τ) →
      WpD F Γ ((IF (BV.band 32 (V "current_block_value") 61440 ==? 0) (
        "zero_flag" ::= BV.lit 8 1) (
        (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12) 10) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12))) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 61440) 12)) 10)) ;;
         "i" ::= V "i" + 1) ;;
        "zero_flag" ::= BV.lit 8 0 ;;
        WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
      IF (BV.band 32 (V "current_block_value") 3840 ==? 0 &&? V "zero_flag" !=? 0) (
        SKIP) (
        (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 3840) 8) 10) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 3840) 8))) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 3840) 8)) 10)) ;;
         "i" ::= V "i" + 1) ;;
        "zero_flag" ::= BV.lit 8 0 ;;
        WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
      IF (BV.band 32 (V "current_block_value") 240 ==? 0 &&? V "zero_flag" !=? 0) (
        SKIP) (
        (IF (BV.ult 32 (BV.lshr 32 (BV.band 32 (V "current_block_value") 240) 4) 10) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.lshr 32 (BV.band 32 (V "current_block_value") 240) 4))) (
           "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.lshr 32 (BV.band 32 (V "current_block_value") 240) 4)) 10)) ;;
         "i" ::= V "i" + 1) ;;
        "zero_flag" ::= BV.lit 8 0 ;;
        WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
      (IF (BV.ult 32 (BV.band 32 (V "current_block_value") 15) 10) (
         "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.add 32 48 (BV.band 32 (V "current_block_value") 15))) (
         "mem"⟦V "buf" + V "i"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 65 (BV.band 32 (V "current_block_value") 15)) 10)) ;;
       "i" ::= V "i" + 1) ;;
      WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;; rest) Q σ := by
    intro σ o1 hP1 ho1 hv1 k1
    refine WpD.seq_assoc ?_
    refine nib3 v _ Q E hP1 hv1 hvr (by omega) ?_
    intro τ1 hP2 hz2 hzv2 hv2
    refine WpD.seq_assoc ?_
    refine nibMid _ _ v 256 _ Q E hP2 hv2 (by wp_eval [hv2, n8]) (by wp_eval [hv2, n8]; omega)
      (by decide) hvr.1 hz2 hzv2 (by simp; split <;> simp <;> omega) ?_
    intro τ2 hP3 hz3 hzv3 hv3
    refine WpD.seq_assoc ?_
    refine nibMid _ _ v 16 _ Q E hP3 hv3 (by wp_eval [hv3, n4]) (by wp_eval [hv3, n4]; omega)
      (by decide) hvr.1 hz3 hzv3 (by simp; split <;> split <;> simp <;> omega) ?_
    intro τ3 hP4 hz4 hzv4 hv4
    refine WpD.seq_assoc ?_
    obtain ⟨hbuf4, hmem4, -⟩ := printed_buf hP4 E
    have hl4 : (o1 ++ ((if v < 4096 then [] else [Ip6Model.xchar (v / 4096 % 16)]) ++
        (if v < 256 then [] else [Ip6Model.xchar (v / 256 % 16)])) ++
        (if v < 16 then [] else [Ip6Model.xchar (v / 16 % 16)])).length ≤ 39 := by
      simp; split <;> split <;> split <;> simp <;> omega
    refine put_nibble τ3 _ (v % 16) _ M buf _ Q (by wp_eval [hv4, n0]) ⟨by omega, by omega⟩ hbuf4
      hP4.2.2.1 hmem4 E.hb (by have := E.hfit; simp at hl4 ⊢; omega) ?_
    intro τ4 h1 h2 h3 h4
    have hP5 := printed_put hP4 h1 h2 h3 h4
    refine room_step E hP5 (by simp at hl4 ⊢; omega) (k1 τ4 ?_)
    simpa [Ip6Model.hexDigits, List.append_assoc] using hP5
  refine WpD.seq_assoc ?_
  obtain ⟨hbuf0, hmem0, -⟩ := printed_buf hP E
  by_cases hj0 : 0 < j
  · refine WpD.ite_true_seq (by wp_eval [hj]; omega) ?_
    refine WpD.seq_assoc ?_
    have hl : (writeBlock M buf o).length = M.length := writeBlock_length (by have := E.hfit; omega)
    refine WpD.store_seq (v := 58) (by wp_value [hbuf0, hP.2.2.1]) (by wp_eval) (by have := E.hb; omega)
      (by wp_eval [hmem0, hl]; have := E.hfit; omega) ?_
    refine WpD.seq_assoc ?_
    refine WpD.lassign_seq rfl ?_
    refine room_step E (o := o ++ [58]) ?hP1 (by simp; omega) ?_
    case hP1 =>
      refine printed_put hP rfl ?_ ?_ ?_
      · simp only [State.updLocal, State.updArr, hmem0]
        rw [show (buf + (o.length : Int)).toNat = buf.toNat + o.length by have := E.hb; omega,
          writeBlock_snoc (by have := E.hfit; omega)]
      · wp_eval [hP.2.2.1]
      · intro y hy; simp [State.updLocal, State.updArr, upd, hy]
    refine digits _ (o ++ [58]) ?_ (by simp; omega) (by simp [State.updLocal, State.updArr, upd, hv]) ?_
    · refine printed_put hP rfl ?_ ?_ ?_
      · simp only [State.updLocal, State.updArr, hmem0]
        rw [show (buf + (o.length : Int)).toNat = buf.toNat + o.length by have := E.hb; omega,
          writeBlock_snoc (by have := E.hfit; omega)]
      · wp_eval [hP.2.2.1]
      · intro y hy; simp [State.updLocal, State.updArr, upd, hy]
    intro τ hτ
    exact k τ (by simpa [blockText, hj0, List.append_assoc] using hτ)
  · refine WpD.ite_false_seq (by wp_eval [hj]; omega) ?_
    refine WpD.skip_seq ?_
    refine digits _ _ hP (by omega) hv ?_
    intro τ hτ
    exact k τ (by simpa [blockText, hj0] using hτ)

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

theorem band_65535 (x : Int) : (((x % 4294967296).toNat &&& 65535 : Nat) : Int) = x % 65536 :=
  band_low x 16 ⟨65536, by decide⟩

theorem band_1 (x : Int) : (((x % 4294967296).toNat &&& 1 : Nat) : Int) = x % 2 :=
  band_low x 1 ⟨2147483648, by decide⟩

theorem getD_flatMap_wordBytes (words : List Int) (i k : Nat) (hk : k < 4) :
    (words.flatMap wordBytes).getD (4 * i + k) 0 = (wordBytes (words.getD i 0)).getD k 0 := by
  induction words generalizing i with
  | nil =>
    simp [wordBytes]
    rcases k with _ | _ | _ | _ | k <;> simp <;> omega
  | cons w ws ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [List.getD_eq_getElem?_getD, Nat.mul_zero, Nat.zero_add]
      rw [List.getElem?_append_left (by simp [wordBytes]; omega)]
      simp
    | succ i =>
      have h := ih i
      simp only [List.getD_eq_getElem?_getD] at h ⊢
      rw [List.getElem?_append_right (by simp [wordBytes]; omega)]
      simp only [wordBytes, List.length_cons, List.length_nil] at h ⊢
      rw [show 4 * (i + 1) + k - (0 + 1 + 1 + 1 + 1) = 4 * i + k by omega, h]
      simp

theorem group_parts (words : List Int) (j : Nat) :
    ip6Group words j = if j % 2 = 0 then htonl (words.getD (j / 2) 0) / 65536 % 65536
      else htonl (words.getD (j / 2) 0) % 65536 := by
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · rw [ifPos (by omega), ip6Group, show 2 * i / 2 = i by omega,
      show 2 * (2 * i) + 1 = 4 * i + 1 by omega, show 2 * (2 * i) = 4 * i + 0 by omega,
      getD_flatMap_wordBytes _ _ _ (by omega), getD_flatMap_wordBytes _ _ _ (by omega)]
    generalize words.getD i 0 = w
    simp only [wordBytes, htonl, List.getD_cons_zero, List.getD_cons_succ]
    have r0 := Int.emod_nonneg w (by decide : (256 : Int) ≠ 0)
    have r1 := Int.emod_nonneg (w / 256) (by decide : (256 : Int) ≠ 0)
    have r2 := Int.emod_nonneg (w / 65536) (by decide : (256 : Int) ≠ 0)
    have r3 := Int.emod_nonneg (w / 16777216) (by decide : (256 : Int) ≠ 0)
    have s0 := Int.emod_lt_of_pos w (by decide : (0 : Int) < 256)
    have s1 := Int.emod_lt_of_pos (w / 256) (by decide : (0 : Int) < 256)
    have s2 := Int.emod_lt_of_pos (w / 65536) (by decide : (0 : Int) < 256)
    have s3 := Int.emod_lt_of_pos (w / 16777216) (by decide : (0 : Int) < 256)
    generalize w % 256 = b0 at *
    generalize w / 256 % 256 = b1 at *
    generalize w / 65536 % 256 = b2 at *
    generalize w / 16777216 % 256 = b3 at *
    omega
  · rw [ifNeg (by omega), ip6Group, show (2 * i + 1) / 2 = i by omega,
      show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega, show 2 * (2 * i + 1) = 4 * i + 2 by omega,
      getD_flatMap_wordBytes _ _ _ (by omega), getD_flatMap_wordBytes _ _ _ (by omega)]
    generalize words.getD i 0 = w
    simp only [wordBytes, htonl, List.getD_cons_zero, List.getD_cons_succ]
    have r0 := Int.emod_nonneg w (by decide : (256 : Int) ≠ 0)
    have r1 := Int.emod_nonneg (w / 256) (by decide : (256 : Int) ≠ 0)
    have r2 := Int.emod_nonneg (w / 65536) (by decide : (256 : Int) ≠ 0)
    have r3 := Int.emod_nonneg (w / 16777216) (by decide : (256 : Int) ≠ 0)
    have s0 := Int.emod_lt_of_pos w (by decide : (0 : Int) < 256)
    have s1 := Int.emod_lt_of_pos (w / 256) (by decide : (0 : Int) < 256)
    have s2 := Int.emod_lt_of_pos (w / 65536) (by decide : (0 : Int) < 256)
    have s3 := Int.emod_lt_of_pos (w / 16777216) (by decide : (0 : Int) < 256)
    generalize w % 256 = b0 at *
    generalize w / 256 % 256 = b1 at *
    generalize w / 65536 % 256 = b2 at *
    generalize w / 16777216 % 256 = b3 at *
    omega

theorem htonl_range (w : Int) : 0 ≤ htonl w ∧ htonl w < 4294967296 := by
  unfold htonl; omega

theorem fetch {σ : State} {rest : Cmd} {Q : Exit → Prop} (x : Var) (e : Expr) (P : BExpr)
    (words : List Int) (j : Nat)
    (he : evalExpr e σ = .ok (words.getD (j / 2) 0))
    (hP : ∀ h, evalBExpr P (σ.updLocal x h) = .ok (decide (j % 2 = 0)))
    (k : WpD TL GL rest Q (σ.updLocal x (ip6Group words j))) :
    WpD TL GL (x ::= CALL "lwip_htonl" [e] ;;
      WHEN P (x ::= BV.lshr 32 (V x) 16) ;; x ::= BV.band 32 (V x) 65535 ;; rest) Q σ := by
  refine htonl_call x e _ he ?_
  have hr := htonl_range (words.getD (j / 2) 0)
  have hg := group_parts words j
  generalize words.getD (j / 2) 0 = w at *
  by_cases hj : j % 2 = 0
  · rw [ifPos hj] at hg
    refine WpD.ite_true_seq (by rw [hP]; simp [hj]) ?_
    refine WpD.lassign_seq (v := htonl w / 65536) (by wp_eval; omega) ?_
    refine WpD.lassign_seq (v := ip6Group words j) (by wp_eval [band_65535]; omega) ?_
    simpa [State.updLocal, Lib.upd_upd_same] using k
  · rw [ifNeg hj] at hg
    refine WpD.ite_false_seq (by rw [hP]; simp [hj]) ?_
    refine WpD.skip_seq ?_
    refine WpD.lassign_seq (v := ip6Group words j) (by wp_eval [band_65535]; omega) ?_
    simpa [State.updLocal, Lib.upd_upd_same] using k

theorem ip6Group_range (words : List Int) (j : Nat) : 0 ≤ ip6Group words j ∧ ip6Group words j < 65536 := by
  rw [group_parts]; have := htonl_range (words.getD (j / 2) 0); split <;> omega

structure NEnv (γ : GlobalState) (M : List Int) (addr buf buflen : Int) (words : List Int) : Prop where
  hM : γ.arrs "mem" = M
  ha0 : 0 ≤ addr
  haM : addr + 4 ≤ M.length
  hb0 : 0 ≤ buf
  hbM : buf + 46 ≤ M.length
  hdis : addr + 4 ≤ buf ∨ buf + 46 ≤ addr
  hw : ∀ k : Nat, k < 4 → words.getD k 0 = M[(addr + k).toNat]?.getD 0
  hbl : 46 ≤ buflen ∧ buflen < 2147483648
  hnp : ¬ NtoaReadsPastAddress words

def NInv (γ : GlobalState) (M : List Int) (addr buf buflen : Int) (words : List Int) (τ : State) : Prop :=
  τ.glob.vars = γ.vars ∧ τ.loc "addr" = addr ∧ τ.loc "buf" = buf ∧ τ.loc "buflen" = buflen ∧
  ((τ.loc "brk" = 0 ∧ ∃ (j : Nat) (st : Ip6Model.NtoaSt), j ≤ 8 ∧
      Ip6Model.blocksFrom (ip6Group words) (8 - j) j st = Ip6Model.ip6Text words ∧
      st.out.length ≤ 5 * j ∧ (st.flag = 0 ∨ st.flag = 1 ∨ st.flag = 2) ∧
      (st.flag = 0 → ∀ i < j, ¬ (ip6Group words i = 0 ∧ ip6Group words (i + 1) = 0)) ∧
      τ.loc "current_block_index" = j ∧ τ.loc "i" = st.out.length ∧
      τ.loc "empty_block_flag" = st.flag ∧ τ.glob.arrs = upd γ.arrs "mem" (writeBlock M buf st.out)) ∨
   (τ.loc "brk" = 1 ∧ τ.loc "i" = (Ip6Model.ip6Text words).length ∧
      (Ip6Model.ip6Text words).length ≤ 40 ∧
      τ.glob.arrs = upd γ.arrs "mem" (writeBlock M buf (Ip6Model.ip6Text words))))

theorem read_word {γ : GlobalState} {M : List Int} {addr buf buflen : Int} {words : List Int}
    (E : NEnv γ M addr buf buflen words) (τ : State) (o : List Int) (IDX : Expr) (k : Nat) (hk : k < 4)
    (ha : τ.loc "addr" = addr) (hm : τ.glob.arrs "mem" = writeBlock M buf o) (ho : o.length ≤ 46)
    (hI : evalExpr IDX τ = .ok k) :
    evalExpr (A "mem" (V "addr" + IDX)) τ = .ok (words.getD k 0) := by
  have hl : (writeBlock M buf o).length = M.length := writeBlock_length (by have := E.hbM; have := E.hb0; omega)
  have hr := getD_writeBlock_out (M := M) (xs := o) (b := buf) (by have := E.hbM; have := E.hb0; omega)
    (a := (addr + k).toNat) (by have := E.hdis; have := E.ha0; have := E.hb0; omega)
  have := E.haM; have := E.ha0; have := E.hb0
  wp_eval [ha, hm, hI, hl, hr, E.hw k hk]
  omega

/-- After printing, the loop's index step and the invariant. -/
theorem print_tail {γ : GlobalState} {M : List Int} {addr buf buflen : Int} {words : List Int}
    (E : NEnv γ M addr buf buflen words) {Q : Exit → Prop} (σ0 : State) (j : Nat) (st : Ip6Model.NtoaSt)
    (flag : Int) (hj8 : j < 8)
    (hblk : Ip6Model.blocksFrom (ip6Group words) (8 - (j + 1)) (j + 1)
      ⟨st.out ++ blockText j (ip6Group words j), flag⟩ = Ip6Model.ip6Text words)
    (hlen : st.out.length ≤ 5 * j) (hfl : flag = 0 ∨ flag = 1 ∨ flag = 2)
    (hf0 : flag = 0 → ∀ i < j + 1, ¬ (ip6Group words i = 0 ∧ ip6Group words (i + 1) = 0))
    (hV : σ0.glob.vars = γ.vars) (ha : σ0.loc "addr" = addr) (hb : σ0.loc "buf" = buf)
    (hbl : σ0.loc "buflen" = buflen) (hbrk : σ0.loc "brk" = 0) (hcont : σ0.loc "cont" = 0)
    (hcbi : σ0.loc "current_block_index" = j) (hcbv : σ0.loc "current_block_value" = ip6Group words j)
    (hi : σ0.loc "i" = st.out.length) (hebf : σ0.loc "empty_block_flag" = flag)
    (hA : σ0.glob.arrs = upd γ.arrs "mem" (writeBlock M buf st.out)) :
    WpD TL GL (WHEN (V "brk" ==? 0 &&? V "cont" ==? 0) printBlockCmd ;;
      WHEN (V "brk" ==? 0) ("current_block_index" ::= BV.add 32 (V "current_block_index") 1))
      (onOk (NInv γ M addr buf buflen words) Q) σ0 := by
  have hg := ip6Group_range words j
  have PE : PEnv σ0 M buf := ⟨hb, E.hb0, by have := E.hbM; have := E.hb0; omega, by rw [hbl]; exact E.hbl⟩
  have hm0 : σ0.glob.arrs "mem" = writeBlock M buf st.out := by rw [hA]; simp [upd]
  refine WpD.ite_true_seq (by wp_eval [hbrk, hcont]) ?_
  refine print_block j _ _ _ PE ⟨rfl, (upd_self_of hm0).symm, hi, fun _ _ _ => rfl⟩ hcbi hj8 hcbv hg
    (by omega) ?_
  intro τ ⟨h1, h2, h3, h4⟩
  have e_brk := h4 "brk" (by decide) (by decide)
  have e_cbi := h4 "current_block_index" (by decide) (by decide)
  have e_a := h4 "addr" (by decide) (by decide)
  have e_b := h4 "buf" (by decide) (by decide)
  have e_bl := h4 "buflen" (by decide) (by decide)
  have e_ebf := h4 "empty_block_flag" (by decide) (by decide)
  have hbt : (blockText j (ip6Group words j)).length ≤ 5 := by
    simp only [blockText, Ip6Model.hexDigits]; split <;> split <;> split <;> split <;> simp
  refine WpD.ite_true (by wp_eval [e_brk, hbrk]) ?_
  refine WpD.lassign (v := j + 1) (by wp_eval [e_cbi, hcbi]; omega) ?_
  simp only [onOk]
  refine ⟨by simp [State.updLocal, h1, hV], by simp [State.updLocal, upd, e_a, ha],
    by simp [State.updLocal, upd, e_b, hb],
    by simp [State.updLocal, upd, e_bl, hbl], Or.inl ⟨?_, j + 1, _, by omega, hblk, ?_,
      hfl, hf0, by simp [State.updLocal, upd], ?_, ?_, ?_⟩⟩
  · simp [State.updLocal, upd, e_brk, hbrk]
  · simp only [List.length_append]; omega
  · simp [State.updLocal, upd, h3]
  · simp [State.updLocal, upd, e_ebf, hebf]
  · simp [State.updLocal, h2, hA, Lib.upd_upd_same]

/-- The `continue` cases: the block written already, the index stepped. -/
theorem cont_tail {γ : GlobalState} {M : List Int} {addr buf buflen : Int} {words : List Int}
    {Q : Exit → Prop} (σ0 : State) (j : Nat) (st : Ip6Model.NtoaSt) (hj8 : j < 8)
    (hblk : Ip6Model.blocksFrom (ip6Group words) (8 - (j + 1)) (j + 1) st = Ip6Model.ip6Text words)
    (hlen : st.out.length ≤ 5 * (j + 1)) (hfl : st.flag = 0 ∨ st.flag = 1 ∨ st.flag = 2)
    (hf0 : st.flag = 0 → ∀ i < j + 1, ¬ (ip6Group words i = 0 ∧ ip6Group words (i + 1) = 0))
    (hV : σ0.glob.vars = γ.vars) (ha : σ0.loc "addr" = addr) (hb : σ0.loc "buf" = buf)
    (hbl : σ0.loc "buflen" = buflen) (hbrk : σ0.loc "brk" = 0) (hcont : σ0.loc "cont" = 1)
    (hcbi : σ0.loc "current_block_index" = j)
    (hi : σ0.loc "i" = st.out.length) (hebf : σ0.loc "empty_block_flag" = st.flag)
    (hA : σ0.glob.arrs = upd γ.arrs "mem" (writeBlock M buf st.out)) :
    WpD TL GL (WHEN (V "brk" ==? 0 &&? V "cont" ==? 0) printBlockCmd ;;
      WHEN (V "brk" ==? 0) ("current_block_index" ::= BV.add 32 (V "current_block_index") 1))
      (onOk (NInv γ M addr buf buflen words) Q) σ0 := by
  refine WpD.ite_false_seq (by wp_eval [hbrk, hcont]) ?_
  refine WpD.skip_seq ?_
  refine WpD.ite_true (by wp_eval [hbrk]) ?_
  refine WpD.lassign (v := j + 1) (by wp_eval [hcbi]; omega) ?_
  simp only [onOk]
  refine ⟨by simp [State.updLocal, hV], by simp [State.updLocal, upd, ha],
    by simp [State.updLocal, upd, hb], by simp [State.updLocal, upd, hbl],
    Or.inl ⟨by simp [State.updLocal, upd, hbrk], j + 1, st, by omega, hblk, hlen, hfl, hf0,
      by simp [State.updLocal, upd], by simp [State.updLocal, upd, hi],
      by simp [State.updLocal, upd, hebf], by simp [State.updLocal, hA]⟩⟩

/-- The `break`: the whole text written. -/
theorem brk_tail {γ : GlobalState} {M : List Int} {addr buf buflen : Int} {words : List Int}
    {Q : Exit → Prop} (σ0 : State)
    (hV : σ0.glob.vars = γ.vars) (ha : σ0.loc "addr" = addr) (hb : σ0.loc "buf" = buf)
    (hbl : σ0.loc "buflen" = buflen) (hbrk : σ0.loc "brk" = 1)
    (hi : σ0.loc "i" = (Ip6Model.ip6Text words).length) (hlen : (Ip6Model.ip6Text words).length ≤ 40)
    (hA : σ0.glob.arrs = upd γ.arrs "mem" (writeBlock M buf (Ip6Model.ip6Text words))) :
    WpD TL GL (WHEN (V "brk" ==? 0 &&? V "cont" ==? 0) printBlockCmd ;;
      WHEN (V "brk" ==? 0) ("current_block_index" ::= BV.add 32 (V "current_block_index") 1))
      (onOk (NInv γ M addr buf buflen words) Q) σ0 := by
  refine WpD.ite_false_seq (by wp_eval [hbrk]) ?_
  refine WpD.skip_seq ?_
  refine WpD.ite_false (by wp_eval [hbrk]) ?_
  exact WpD.skip ⟨hV, ha, hb, hbl, Or.inr ⟨hbrk, hi, hlen, hA⟩⟩

/-- `buf[i++] = ':'; if (i >= buflen) return NULL;` -/
theorem put58 {σ : State} {rest : Cmd} {Q : Exit → Prop} {M : List Int} {buf : Int} (o : List Int)
    (hbuf : σ.loc "buf" = buf) (hi : σ.loc "i" = o.length)
    (hmem : σ.glob.arrs "mem" = writeBlock M buf o) (hb0 : 0 ≤ buf) (hfit : buf + 46 ≤ M.length)
    (ho : o.length < 45) (hbl : 46 ≤ σ.loc "buflen" ∧ σ.loc "buflen" < 2147483648)
    (k : ∀ τ : State, τ.glob.vars = σ.glob.vars →
      τ.glob.arrs = upd σ.glob.arrs "mem" (writeBlock M buf (o ++ [58])) →
      τ.loc "i" = o.length + 1 → (∀ y, y ≠ "i" → τ.loc y = σ.loc y) → WpD TL GL rest Q τ) :
    WpD TL GL (("mem"⟦V "buf" + V "i"⟧ ::= 58 ;; "i" ::= V "i" + 1 ;;
      WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;; rest) Q σ := by
  refine WpD.seq_assoc ?_
  have hl : (writeBlock M buf o).length = M.length := writeBlock_length (by omega)
  refine WpD.store_seq (v := 58) (by wp_value [hbuf, hi]) (by wp_eval) (by omega)
    (by wp_eval [hmem, hl]; omega) ?_
  refine WpD.seq_assoc ?_
  refine WpD.lassign_seq rfl ?_
  refine room_ok _ (o.length + 1) _ Q (by wp_eval [hi]) (by simpa [State.updLocal, State.updArr, upd] using hbl)
    (by omega) (k _ rfl ?_ (by wp_eval [hi]) (fun y hy => by simp [State.updLocal, State.updArr, upd, hy]))
  simp only [State.updLocal, State.updArr, hmem]
  rw [show (buf + (o.length : Int)).toNat = buf.toNat + o.length by omega, writeBlock_snoc (by omega)]

theorem fetch_seq {σ : State} {d tail : Cmd} {Q : Exit → Prop} (x : Var) (e : Expr) (P : BExpr)
    (words : List Int) (j : Nat)
    (he : evalExpr e σ = .ok (words.getD (j / 2) 0))
    (hP : ∀ h, evalBExpr P (σ.updLocal x h) = .ok (decide (j % 2 = 0)))
    (k : WpD TL GL (d ;; tail) Q (σ.updLocal x (ip6Group words j))) :
    WpD TL GL ((x ::= CALL "lwip_htonl" [e] ;;
      WHEN P (x ::= BV.lshr 32 (V x) 16) ;; x ::= BV.band 32 (V x) 65535 ;; d) ;; tail) Q σ := by
  refine WpD.seq_assoc ?_
  refine htonl_call x e _ he ?_
  refine WpD.seq_assoc ?_
  have hr := htonl_range (words.getD (j / 2) 0)
  have hg := group_parts words j
  generalize words.getD (j / 2) 0 = w at *
  by_cases hj : j % 2 = 0
  · rw [ifPos hj] at hg
    refine WpD.ite_true_seq (by rw [hP]; simp [hj]) ?_
    refine WpD.lassign_seq (v := htonl w / 65536) (by wp_eval; omega) ?_
    refine WpD.seq_assoc ?_
    refine WpD.lassign_seq (v := ip6Group words j) (by wp_eval [band_65535]; omega) ?_
    simpa [State.updLocal, Lib.upd_upd_same] using k
  · rw [ifNeg hj] at hg
    refine WpD.ite_false_seq (by rw [hP]; simp [hj]) ?_
    refine WpD.skip_seq ?_
    refine WpD.seq_assoc ?_
    refine WpD.lassign_seq (v := ip6Group words j) (by wp_eval [band_65535]; omega) ?_
    simpa [State.updLocal, Lib.upd_upd_same] using k

theorem blocks_step {g : Nat → Int} {j : Nat} {st st' : Ip6Model.NtoaSt} {T : List Int} (hj : j < 8)
    (h : Ip6Model.blocksFrom g (8 - j) j st = T) (hb : Ip6Model.block g j st = .inl st') :
    Ip6Model.blocksFrom g (8 - (j + 1)) (j + 1) st' = T := by
  rw [show 8 - j = (8 - (j + 1)) + 1 by omega] at h
  simp only [Ip6Model.blocksFrom, hb] at h
  exact h

theorem blocks_brk {g : Nat → Int} {j : Nat} {st : Ip6Model.NtoaSt} {T out : List Int} (hj : j < 8)
    (h : Ip6Model.blocksFrom g (8 - j) j st = T) (hb : Ip6Model.block g j st = .inr out) : out = T := by
  rw [show 8 - j = (8 - (j + 1)) + 1 by omega] at h
  simp only [Ip6Model.blocksFrom, hb] at h
  exact h

theorem blockText_len (j : Nat) (v : Int) : (blockText j v).length ≤ 5 := by
  simp only [blockText, Ip6Model.hexDigits]; split <;> split <;> split <;> split <;> simp

def blockPassCmd : Cmd :=
    "current_block_value" ::= CALL "lwip_htonl" [A "mem" (V "addr" + BV.lshr 32 (V "current_block_index") 1)] ;;
    WHEN (BV.band 32 (V "current_block_index") 1 ==? 0) (
      "current_block_value" ::= BV.lshr 32 (V "current_block_value") 16) ;;
    "current_block_value" ::= BV.band 32 (V "current_block_value") 65535 ;;
    "cont" ::= 0 ;;
    IF (V "current_block_value" ==? 0) (
      IF (V "current_block_index" ==? 7 &&? V "empty_block_flag" ==? 1) (
        ("mem"⟦V "buf" + V "i"⟧ ::= 58 ;;
         "i" ::= V "i" + 1 ;;
         WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
        "brk" ::= 1) (
        IF (V "empty_block_flag" ==? 0) (
          "next_block_value" ::= CALL "lwip_htonl" [A "mem" (V "addr" + BV.lshr 32 (BV.add 32 (V "current_block_index") 1) 1)] ;;
          WHEN (BV.band 32 (V "current_block_index") 1 ==? 1) (
            "next_block_value" ::= BV.lshr 32 (V "next_block_value") 16) ;;
          "next_block_value" ::= BV.band 32 (V "next_block_value") 65535 ;;
          WHEN (V "next_block_value" ==? 0) (
            "empty_block_flag" ::= BV.lit 8 1 ;;
            ("mem"⟦V "buf" + V "i"⟧ ::= 58 ;;
             "i" ::= V "i" + 1 ;;
             WHEN (BV.sle 32 (V "buflen") (V "i")) (RETURN 0)) ;;
            "cont" ::= 1)) (
          WHEN (V "empty_block_flag" ==? 1) ("cont" ::= 1)))) (
      WHEN (V "empty_block_flag" ==? 1) ("empty_block_flag" ::= BV.lit 8 2)) ;;
    WHEN (V "brk" ==? 0 &&? V "cont" ==? 0) printBlockCmd ;;
    WHEN (V "brk" ==? 0) ("current_block_index" ::= BV.add 32 (V "current_block_index") 1)

theorem block_pass {γ : GlobalState} {M : List Int} {addr buf buflen : Int} {words : List Int}
    (E : NEnv γ M addr buf buflen words) {Q : Exit → Prop} (τ : State) (j : Nat) (st : Ip6Model.NtoaSt)
    (hj8 : j < 8)
    (hblk : Ip6Model.blocksFrom (ip6Group words) (8 - j) j st = Ip6Model.ip6Text words)
    (hlen : st.out.length ≤ 5 * j) (hfl : st.flag = 0 ∨ st.flag = 1 ∨ st.flag = 2)
    (hf0 : st.flag = 0 → ∀ i < j, ¬ (ip6Group words i = 0 ∧ ip6Group words (i + 1) = 0))
    (hV : τ.glob.vars = γ.vars) (ha : τ.loc "addr" = addr) (hb : τ.loc "buf" = buf)
    (hbl : τ.loc "buflen" = buflen) (hbrk : τ.loc "brk" = 0)
    (hcbi : τ.loc "current_block_index" = j)
    (hi : τ.loc "i" = st.out.length) (hebf : τ.loc "empty_block_flag" = st.flag)
    (hA : τ.glob.arrs = upd γ.arrs "mem" (writeBlock M buf st.out)) :
    WpD TL GL blockPassCmd (onOk (NInv γ M addr buf buflen words) Q) τ := by
  have hm0 : τ.glob.arrs "mem" = writeBlock M buf st.out := by rw [hA]; simp [upd]
  have hb0 := E.hb0
  have hbM := E.hbM
  have hblr := E.hbl
  refine fetch "current_block_value" _ _ words j
    (read_word E τ st.out _ (j / 2) (by omega) ha hm0 (show st.out.length ≤ 46 by omega)
      (by wp_eval [hcbi]; omega))
    (fun h => by wp_eval [hcbi, band_1]; simp only [decide_eq_decide]; omega) ?_
  refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
  generalize hg : ip6Group words = g at *
  have hgr : 0 ≤ g j ∧ g j < 65536 := by rw [← hg]; exact ip6Group_range words j
  -- the state facts at this point
  generalize hτ1 : (τ.updLocal "current_block_value" (g j)).updLocal "cont" 0 = τ1
  have f_V : τ1.glob.vars = γ.vars := by rw [← hτ1]; exact hV
  have f_A : τ1.glob.arrs = upd γ.arrs "mem" (writeBlock M buf st.out) := by rw [← hτ1]; exact hA
  have f_a : τ1.loc "addr" = addr := by rw [← hτ1]; simp [State.updLocal, upd, ha]
  have f_b : τ1.loc "buf" = buf := by rw [← hτ1]; simp [State.updLocal, upd, hb]
  have f_bl : τ1.loc "buflen" = buflen := by rw [← hτ1]; simp [State.updLocal, upd, hbl]
  have f_brk : τ1.loc "brk" = 0 := by rw [← hτ1]; simp [State.updLocal, upd, hbrk]
  have f_cont : τ1.loc "cont" = 0 := by rw [← hτ1]; simp [State.updLocal, upd]
  have f_cbi : τ1.loc "current_block_index" = j := by rw [← hτ1]; simp [State.updLocal, upd, hcbi]
  have f_cbv : τ1.loc "current_block_value" = g j := by rw [← hτ1]; simp [State.updLocal, upd]
  have f_i : τ1.loc "i" = st.out.length := by rw [← hτ1]; simp [State.updLocal, upd, hi]
  have f_ebf : τ1.loc "empty_block_flag" = st.flag := by rw [← hτ1]; simp [State.updLocal, upd, hebf]
  have f_m : τ1.glob.arrs "mem" = writeBlock M buf st.out := by rw [f_A]; simp [upd]
  clear hτ1
  have hbt := blockText_len j (g j)
  by_cases hv0 : g j = 0
  · refine WpD.ite_true_seq (by wp_eval [f_cbv, hv0]) ?_
    by_cases h71 : j = 7 ∧ st.flag = 1
    · refine WpD.ite_true_seq (by wp_eval [f_cbi, f_ebf, h71.1, h71.2]; rfl) ?_
      refine WpD.seq_assoc ?_
      refine put58 st.out f_b f_i f_m hb0 hbM (by omega) (by rw [f_bl]; exact hblr) ?_
      intro τ2 h1 h2 h3 h4
      refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
      have hbk : Ip6Model.block g j st = .inr (st.out ++ [58]) := by
        obtain ⟨rfl, h1⟩ := h71
        simp [Ip6Model.block, hv0, h1]
      have hT := blocks_brk hj8 hblk hbk
      refine brk_tail _ (by simp [State.updLocal, h1, f_V]) (by simp [State.updLocal, upd, h4 "addr" (by decide), f_a])
        (by simp [State.updLocal, upd, h4 "buf" (by decide), f_b]) (by simp [State.updLocal, upd, h4 "buflen" (by decide), f_bl])
        (by simp [State.updLocal, upd]) (by simp [State.updLocal, upd, h3, ← hT]) (by rw [← hT]; simp; omega)
        (by simp [State.updLocal, h2, f_A, Lib.upd_upd_same, ← hT])
    · refine WpD.ite_false_seq (by wp_eval [f_cbi, f_ebf]; omega) ?_
      rcases hfl with f0 | f1 | f2
      · -- no `::` yet: look ahead
        have hj7 : j < 7 := by
          refine Nat.lt_of_le_of_ne (by omega) fun e => E.hnp ⟨?_, ?_⟩
          · rw [hg, ← e]; exact hv0
          · rw [hg]; exact fun i hi => hf0 f0 i (by omega)
        refine WpD.ite_true_seq (by wp_eval [f_ebf, f0]) ?_
        refine fetch_seq "next_block_value" _ _ words (j + 1)
          (read_word E τ1 st.out _ ((j + 1) / 2) (by omega) f_a f_m (by omega) (by wp_eval [f_cbi]; omega))
          (fun h => by wp_eval [f_cbi, band_1]; simp only [decide_eq_decide]; omega) ?_
        rw [hg]
        by_cases hn0 : g (j + 1) = 0
        · refine WpD.ite_true_seq (by wp_eval [hn0]) ?_
          refine WpD.seq_assoc ?_
          refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
          refine WpD.seq_assoc ?_
          refine put58 st.out (by simp [State.updLocal, upd, f_b]) (by simp [State.updLocal, upd, f_i])
            f_m hb0 hbM (by omega) (by simp only [State.updLocal, upd]; simp; rw [f_bl]; exact hblr) ?_
          intro τ2 h1 h2 h3 h4
          refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
          have hbk : Ip6Model.block g j st = .inl ⟨st.out ++ [58], 1⟩ := by
            simp [Ip6Model.block, hv0, h71, f0, hn0]
          refine cont_tail _ j ⟨st.out ++ [58], 1⟩ hj8 (by rw [hg]; exact blocks_step hj8 hblk hbk)
            (by simp; omega) (by simp) (by simp) (by simp [State.updLocal, h1, f_V])
            (by simp [State.updLocal, upd, h4 "addr" (by decide), f_a])
            (by simp [State.updLocal, upd, h4 "buf" (by decide), f_b])
            (by simp [State.updLocal, upd, h4 "buflen" (by decide), f_bl])
            (by simp [State.updLocal, upd, h4 "brk" (by decide), f_brk]) (by simp [State.updLocal, upd])
            (by simp [State.updLocal, upd, h4 "current_block_index" (by decide), f_cbi]) (by simp [State.updLocal, upd, h3])
            (by simp [State.updLocal, upd, h4 "empty_block_flag" (by decide)])
            (by simp [State.updLocal, h2, f_A, Lib.upd_upd_same])
        · refine WpD.ite_false_seq (by wp_eval [hn0]) ?_
          refine WpD.skip_seq ?_
          have hbk : Ip6Model.block g j st = .inl ⟨st.out ++ blockText j (g j), 0⟩ := by
            simp [Ip6Model.block, hv0, h71, f0, hn0, blockText]
          refine print_tail E _ j st 0 hj8 (by rw [hg]; exact blocks_step hj8 hblk hbk) hlen (by simp) ?_
            (by simp [State.updLocal, f_V]) (by simp [State.updLocal, upd, f_a])
            (by simp [State.updLocal, upd, f_b]) (by simp [State.updLocal, upd, f_bl])
            (by simp [State.updLocal, upd, f_brk]) (by simp [State.updLocal, upd, f_cont])
            (by simp [State.updLocal, upd, f_cbi]) (by simp [State.updLocal, upd, f_cbv, hg])
            (by simp [State.updLocal, upd, f_i]) (by simp [State.updLocal, upd, f_ebf, f0])
            (by simp [State.updLocal, f_A])
          intro _ i hi' ⟨e1, e2⟩
          rw [hg] at e1 e2
          by_cases hij : i = j
          · subst hij; exact hn0 e2
          · exact hf0 f0 i (by omega) ⟨e1, e2⟩
      · -- inside the `::` run
        have hj7 : j ≠ 7 := fun e => h71 ⟨e, f1⟩
        refine WpD.ite_false_seq (by wp_eval [f_ebf, f1]) ?_
        refine WpD.ite_true_seq (by wp_eval [f_ebf, f1]) ?_
        refine WpD.lassign_seq (v := 1) (by wp_eval) ?_
        have hbk : Ip6Model.block g j st = .inl st := by
          simp [Ip6Model.block, hv0, hj7, f1]
        refine cont_tail _ j st hj8 (by rw [hg]; exact blocks_step hj8 hblk hbk) (by omega) (Or.inr (Or.inl f1))
          (by intro e; rw [f1] at e; simp at e) (by simp [State.updLocal, f_V])
          (by simp [State.updLocal, upd, f_a]) (by simp [State.updLocal, upd, f_b])
          (by simp [State.updLocal, upd, f_bl]) (by simp [State.updLocal, upd, f_brk])
          (by simp [State.updLocal, upd]) (by simp [State.updLocal, upd, f_cbi])
          (by simp [State.updLocal, upd, f_i]) (by simp [State.updLocal, upd, f_ebf])
          (by simp [State.updLocal, f_A])
      · -- after the `::` run
        refine WpD.ite_false_seq (by wp_eval [f_ebf, f2]) ?_
        refine WpD.ite_false_seq (by wp_eval [f_ebf, f2]) ?_
        refine WpD.skip_seq ?_
        have hbk : Ip6Model.block g j st = .inl ⟨st.out ++ blockText j (g j), 2⟩ := by
          simp [Ip6Model.block, hv0, f2, blockText]
        refine print_tail E _ j st 2 hj8 (by rw [hg]; exact blocks_step hj8 hblk hbk) hlen (by simp)
          (by intro e; simp at e) (by simp [f_V]) f_a f_b f_bl f_brk f_cont f_cbi
          (by simp [f_cbv, hg]) f_i (by simp [f_ebf, f2]) f_A
  · refine WpD.ite_false_seq (by wp_eval [f_cbv, hv0]) ?_
    by_cases h1 : st.flag = 1
    · refine WpD.ite_true_seq (by wp_eval [f_ebf, h1]) ?_
      refine WpD.lassign_seq (v := 2) (by wp_eval) ?_
      have hbk : Ip6Model.block g j st = .inl ⟨st.out ++ blockText j (g j), 2⟩ := by
        simp [Ip6Model.block, hv0, h1, blockText]
      refine print_tail E _ j st 2 hj8 (by rw [hg]; exact blocks_step hj8 hblk hbk) hlen (by simp)
        (by intro e; simp at e) (by simp [State.updLocal, f_V])
        (by simp [State.updLocal, upd, f_a]) (by simp [State.updLocal, upd, f_b])
        (by simp [State.updLocal, upd, f_bl]) (by simp [State.updLocal, upd, f_brk])
        (by simp [State.updLocal, upd, f_cont]) (by simp [State.updLocal, upd, f_cbi])
        (by simp [State.updLocal, upd, f_cbv, hg]) (by simp [State.updLocal, upd, f_i])
        (by simp [State.updLocal, upd]) (by simp [State.updLocal, f_A])
    · refine WpD.ite_false_seq (by wp_eval [f_ebf]; exact h1) ?_
      refine WpD.skip_seq ?_
      have hbk : Ip6Model.block g j st = .inl ⟨st.out ++ blockText j (g j), st.flag⟩ := by
        simp [Ip6Model.block, hv0, h1, blockText]
      refine print_tail E _ j st st.flag hj8 (by rw [hg]; exact blocks_step hj8 hblk hbk) hlen hfl ?_
        (by simp [f_V]) f_a f_b f_bl f_brk f_cont f_cbi (by simp [f_cbv, hg]) f_i f_ebf f_A
      intro f0 i hi' ⟨e1, e2⟩
      rw [hg] at e1 e2
      by_cases hij : i = j
      · subst hij; exact hv0 e1
      · by_cases hij' : i + 1 = j
        · subst hij'; exact hv0 e2
        · exact hf0 f0 i (by omega) ⟨e1, e2⟩

set_option maxRecDepth 20000 in
theorem ip6Ntoa_wp : ProcWp GL Ip6Ntoa.contract TL "ip6addr_ntoa_r" := by
  refine ⟨ip6addr_ntoa_r, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hlen with
  | [addr, buf, buflen], hl =>
  clear hl hlen
  simp only [Ip6Ntoa.contract, Ip6Ntoa.spec, ReturnSpec.toContract, Contract.returning] at hpre ⊢
  obtain ⟨⟨ha0, -, hah⟩, hnp, hbff, ⟨hb0, -, hbh⟩, hdis, himg, hbl1, hbl2, hcap, hh0, hh8⟩ := hpre
  simp only [IP6ADDR_STRLEN_MAX, IP6_ADDR_CELLS, memory, Int.ofNat_eq_natCast, Disjoint,
    StaticMemory.firstFree, StaticMemory.ip4MappedHeaderAddr, StaticMemory.ip4MappedHeader,
    List.length_cons, List.length_nil] at hah hbff hbh hdis hbl1 hcap hh8 ⊢
  have hw : ∀ k : Nat, k < 4 → (region γ addr 4).getD k 0 = (γ.arrs "mem")[(addr + k).toNat]?.getD 0 :=
    fun k hk => region_getD γ addr k hk ha0 (by omega)
  rw [show calleeEntry γ ip6addr_ntoa_r [addr, buf, buflen] =
    ⟨γ, assignParams ["addr", "buf", "buflen"] [addr, buf, buflen]⟩ from rfl]
  simp only [ip6addr_ntoa_r, ip6addr_ntoa_rBody]
  have hw0 := hw 0 (by omega)
  have hw1 := hw 1 (by omega)
  have hw2 := hw 2 (by omega)
  have hw3 := hw 3 (by omega)
  simp only [Int.natCast_zero, Int.add_zero] at hw0
  push_cast at hw1 hw2 hw3
  generalize hM : γ.arrs "mem" = M at *
  generalize hwords : region γ addr 4 = words at *
  by_cases hmap : Ip6Model.isMapped words
  · have hmap' := hmap
    simp only [Ip6Model.isMapped, IP4_MAPPED_WORD2] at hmap'
    refine WpD.ite_true_seq (by
      wp_eval [hM]; simp only [Int.add_zero]
      exact ⟨⟨⟨⟨by omega, by omega⟩, by rw [← hw0]; exact hmap'.1⟩, ⟨by omega, by omega⟩,
        by rw [← hw1]; exact hmap'.2.1⟩, ⟨by omega, by omega⟩, by rw [← hw2]; exact hmap'.2.2⟩) ?_
    wp_step
    wp_step
    wp_call
    case pre => trivial
    case post =>
    rintro v γ1 h1
    simp only [ArenaAlloc.spec] at h1
    rw [ifNeg (by wp_eval; omega)] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [Globals.setVar]
    repeat (refine WpD.seq_assoc ?_)
    refine WpD.ite_false_seq (by wp_eval; omega) ?_
    refine WpD.skip_seq ?_; ra
    refine WpD.lassign_seq (v := buf + 7) (by wp_eval) ?_; ra
    refine WpD.lassign_seq (v := buflen - 7) (by wp_eval; omega) ?_; ra
    refine WpD.ite_false_seq (by
      wp_eval [bmod32 (x := buflen) (by omega) (by omega), bmod32 (x := 8) (by omega) (by omega)]; omega) ?_
    refine WpD.skip_seq ?_; ra
    wp_call
    case pre =>
      simp only [Memcpy.spec, FitsSize, RegionValid, Disjoint, memory]
      wp_eval [hM]
      omega
    case post =>
    rintro γ2 rfl
    have hreg : ∀ γ' : GlobalState, γ'.arrs "mem" = M →
        (region γ' 1 8).map (BV.norm 8) = StaticMemory.ip4MappedHeader := fun γ' h' =>
      header_region γ' (by rw [h', ← hM]; exact himg)
    rw [hreg _ (by simp [State.updLocal, State.updGVar, hM])]
    simp only [withMemory, Globals.putArr, State.updLocal, State.updGVar, memory] ; ra
    generalize hH : γ.vars "heap_top" = h at *
    have hM2 : (writeBlock M buf StaticMemory.ip4MappedHeader).length = M.length :=
      writeBlock_length (by simp [StaticMemory.ip4MappedHeader]; omega)
    have hr3 : (writeBlock M buf StaticMemory.ip4MappedHeader)[(addr + 3).toNat]?.getD 0 = words.getD 3 0 := by
      rw [hw3, getD_writeBlock_out (by simp [StaticMemory.ip4MappedHeader]; omega)
        (by simp [StaticMemory.ip4MappedHeader]; omega)]
    refine WpD.store_seq (by wp_value) (by wp_value [hM, hM2, hr3]) (by omega)
      (by wp_eval [hM, hM2]; omega) ?_
    wp_call
    case pre =>
      simp only [Ip4Ntoa.spec, BelowArena, ArenaRoom, IP4_ADDR_CELLS, IP4ADDR_STRLEN_MAX, memory,
        Int.ofNat_eq_natCast]
      wp_eval [hM, hM2, hH]
      omega
    case post =>
    rintro v γ4 ⟨rfl, C4, rfl, hC4⟩
    simp only [withMemory, Globals.putArr, State.updLocal, State.updGVar, State.updArr, memory, cell] at hC4 ⊢
    wp_eval [hM, hH] at hC4
    ra
    refine WpD.ite_false_seq (by wp_eval) ?_
    refine WpD.skip_seq ?_; ra
    wp_step
    refine retv_seq rfl ?_
    simp only [State.updLocal, State.updGVar, State.updArr]
    wp_eval
    refine ⟨C4, by rw [upd_self_of hH], ?_⟩
    have hT := ip4Text_text (words.getD 3 0)
    rw [ifPos (by omega), ← List.getD_eq_getElem?_getD] at hC4
    simp only [Ip6Model.ip6Text, ifPos hmap, Ip6Model.mappedPrefix]
    rw [List.append_assoc]
    exact mapped_agree (P := List.take 7 StaticMemory.ip4MappedHeader) (by decide) hC4 hb0
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by omega) (by simp)
  · have hmap' := hmap
    simp only [Ip6Model.isMapped, IP4_MAPPED_WORD2] at hmap'
    refine WpD.ite_false_seq (by
      wp_eval [hM]; simp only [Int.add_zero]
      rw [← hw0, ← hw1, ← hw2]
      omega) ?_
    refine WpD.skip_seq ?_
    refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
    refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
    refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
    refine WpD.lassign_seq (v := 0) (by wp_eval) ?_
    rw [show IP6_ADDR_CELLS = 4 from rfl, hwords] at hnp
    have E : NEnv γ M addr buf buflen words :=
      ⟨hM, ha0, by omega, hb0, by omega, hdis, hw, ⟨hbl1, hbl2⟩, hnp⟩
    have hT0 : Ip6Model.ip6Text words = Ip6Model.blocksFrom (ip6Group words) 8 0 ⟨[], 0⟩ := by
      simp [Ip6Model.ip6Text, hmap]
    wp_while (NInv γ M addr buf buflen words)
    case init =>
      refine ⟨rfl, by simp [State.updLocal, upd, assignParams], by simp [State.updLocal, upd, assignParams],
        by simp [State.updLocal, upd, assignParams], Or.inl ⟨by simp [State.updLocal, upd], 0, ⟨[], 0⟩,
        by omega, hT0.symm, by simp, by simp, fun _ i hi => absurd hi (Nat.not_lt_zero _),
        by simp [State.updLocal, upd], by simp [State.updLocal, upd], by simp [State.updLocal, upd], ?_⟩⟩
      rw [writeBlock_nil (by omega), ← hM, Lib.upd_eta]; rfl
    case guard =>
      intro τ hτ
      exact ⟨_, by wp_eval; rfl⟩
    case body =>
      rintro τ ⟨hV, ha, hb, hbl, ⟨hbrk, j, st, hj, hblk, hlen, hfl, hf0, hcbi, hi, hebf, hA⟩ | ⟨hbrk, -⟩⟩ hg
      · have hj8 : j < 8 := by
          wp_eval [hcbi, hbrk] at hg; omega
        exact block_pass E τ j st hj8 hblk hlen hfl hf0 hV ha hb hbl hbrk hcbi hi hebf hA
      · wp_eval [hbrk] at hg
    case exit =>
      rintro τ ⟨hV, ha, hb, hbl, hcase⟩ hg
      obtain ⟨hi, hlen, hA⟩ : τ.loc "i" = (Ip6Model.ip6Text words).length ∧
          (Ip6Model.ip6Text words).length ≤ 40 ∧
          τ.glob.arrs = upd γ.arrs "mem" (writeBlock M buf (Ip6Model.ip6Text words)) := by
        rcases hcase with ⟨hbrk, j, st, hj, hblk, hlen, -, -, hcbi, hi, -, hA⟩ | ⟨-, hi, hlen, hA⟩
        · have hj8 : j = 8 := by wp_eval [hcbi, hbrk] at hg; omega
          subst hj8
          simp only [Nat.sub_self, Ip6Model.blocksFrom] at hblk
          rw [← hblk]; exact ⟨hi, by omega, hA⟩
        · exact ⟨hi, hlen, hA⟩
      generalize Ip6Model.ip6Text words = T at *
      have hm : τ.glob.arrs "mem" = writeBlock M buf T := by rw [hA]; simp [upd]
      have hl : (writeBlock M buf T).length = M.length := writeBlock_length (by omega)
      refine WpD.store_seq (v := 0) (by wp_value [hb, hi]) (by wp_eval) (by omega)
        (by wp_eval [hm, hl]; omega) ?_
      refine WpD.retv (v := buf) (by wp_eval [hb]) ?_
      refine ⟨rfl, writeBlock M buf (T ++ [0]), ?_, ⟨rfl, fun _ _ => rfl⟩⟩
      simp only [State.updArr, hm]
      rw [show (buf + (T.length : Int)).toNat = buf.toNat + T.length by omega, writeBlock_snoc (by omega)]
      simp only [withMemory, Globals.putArr, hA, Lib.upd_upd_same, ← hV]

theorem lwip_ip6addr_ntoa_r_ok :
    LHL.WP.ProcWp (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable) Lwip.IntermediateSpecs.Ip6Ntoa.contract Lwip.Specs.library.table "ip6addr_ntoa_r" :=
  ip6Ntoa_wp
