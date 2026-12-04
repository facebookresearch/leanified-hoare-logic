open LHL.WP LHL.Bench.Clib.Lwip LHL.Bench.Clib.Lwip.TCB
  LHL.Bench.Clib.Lwip.IntermediateSpecs

abbrev TL : ProcTable := Lwip.Specs.library.table

abbrev GL : Contracts := specContracts TL Lwip.Specs.contractTable

theorem decimal_cases (b : Int) :
    (b < 10 ∧ Ip4Model.decimal b = [48 + b]) ∨
    (10 ≤ b ∧ b < 100 ∧ Ip4Model.decimal b = [48 + b / 10, 48 + b % 10]) ∨
    (100 ≤ b ∧ Ip4Model.decimal b = [48 + b / 100, 48 + b / 10 % 10, 48 + b % 10]) := by
  unfold Ip4Model.decimal
  by_cases h1 : b < 10
  · simp [h1]
  · by_cases h2 : b < 100
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

theorem decimal_length (b : Int) :
    1 ≤ (Ip4Model.decimal b).length ∧ (Ip4Model.decimal b).length ≤ 3 := by
  rcases decimal_cases b with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [h]

/-- The digit loop stops after `(decimal b).length` passes. -/
theorem decimal_quot (b : Int) (hb : 0 ≤ b ∧ b < 256) (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ 3) :
    b / 10 ^ j = 0 ↔ (Ip4Model.decimal b).length ≤ j := by
  obtain _ | _ | _ | _ | j := j
  all_goals first | omega | skip
  all_goals rcases decimal_cases b with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [h] <;> omega

def digMem (M : List Int) (ap inv b : Int) : Nat → List Int
  | 0 => M
  | j + 1 => ((digMem M ap inv b j).set ap.toNat (b / 10 ^ (j + 1))).set (inv + j).toNat
      (48 + b / 10 ^ j % 10)

theorem digMem_length (M : List Int) (ap inv b : Int) (j : Nat) :
    (digMem M ap inv b j).length = M.length := by
  induction j with
  | zero => rfl
  | succ j ih => simp [digMem, ih]

theorem digMem_ap (M : List Int) (ap inv b : Int) (j : Nat) (hap : 0 ≤ ap)
    (hlt : ap.toNat < M.length) (hinv0 : 0 ≤ inv) (hinv : ap < inv ∨ inv + 3 ≤ ap) (hj : j ≤ 3)
    (hb : M[ap.toNat]?.getD 0 = b) :
    (digMem M ap inv b j)[ap.toNat]?.getD 0 = b / 10 ^ j := by
  induction j with
  | zero => simpa [digMem] using hb
  | succ j ih =>
    simp only [digMem]
    rw [Lib.getD_set_ne (by omega), Lib.getD_set_self (by rw [digMem_length]; exact hlt)]

theorem upd_self_of {α β : Type} [DecidableEq α] {f : α → β} {a : α} {v : β} (h : f a = v) :
    upd f a v = f := by
  subst h; exact Lib.upd_eta

theorem val_add_ofVal (w : Nat) (a b : Int) :
    BV.val (BV.ofVal w a + BV.ofVal w b) = (a + b) % 2 ^ w := by
  have h := @Lib.bvBinop_add w a b
  simp only [BvBinOp.apply, Except.ok.injEq] at h
  exact h

theorem val_sub_ofVal (w : Nat) (a b : Int) :
    BV.val (BV.ofVal w a - BV.ofVal w b) = (a - b) % 2 ^ w := by
  have h := @Lib.bvBinop_sub w a b
  simp only [BvBinOp.apply, Except.ok.injEq] at h
  exact h

def digitLoop : Cmd :=
  WHILE (V "more" !=? 0) (
    "rem" ::= BV.urem 8 (A "mem" (V "ap")) 10 ;;
    "mem"⟦V "ap"⟧ ::= BV.udiv 8 (A "mem" (V "ap")) 10 ;;
    "mem"⟦V "inv" + V "i"⟧ ::= BV.cast 8 (48 + V "rem") ;;
    "i" ::= BV.add 8 (V "i") 1 ;;
    "more" ::= A "mem" (V "ap"))

/-- The state after `j` passes of the digit loop. -/
def digSt (σ : State) (ap inv b : Int) (j : Nat) (r : Int) : State :=
  { glob := { vars := σ.glob.vars, arrs := upd σ.glob.arrs "mem" (digMem (σ.glob.arrs "mem") ap inv b j) },
    loc := upd (upd (upd σ.loc "rem" r) "i" j) "more" (if j = 0 then 1 else b / 10 ^ j) }

theorem digit_loop {F : ProcTable} {Γ : Contracts} (σ : State) (ap inv b : Int)
    (hap : σ.loc "ap" = ap) (hinv : σ.loc "inv" = inv) (hi : σ.loc "i" = 0) (hm : σ.loc "more" = 1)
    (hb : 0 ≤ b ∧ b < 256) (h0 : 0 ≤ ap) (hlt : ap.toNat < (σ.glob.arrs "mem").length)
    (hinv0 : 0 ≤ inv) (hinvlt : inv + 3 ≤ (σ.glob.arrs "mem").length)
    (hdis : ap < inv ∨ inv + 3 ≤ ap) (hval : (σ.glob.arrs "mem")[ap.toNat]?.getD 0 = b) :
    WpD F Γ digitLoop (okOnly fun τ => ∃ r, τ = digSt σ ap inv b (Ip4Model.decimal b).length r) σ := by
  have hk := (decimal_length b)
  wp_while (fun τ => ∃ j r, j ≤ (Ip4Model.decimal b).length ∧ τ = digSt σ ap inv b j r)
  case init =>
    refine ⟨0, σ.loc "rem", by omega, ?_⟩
    simp only [digSt, digMem, Lib.upd_eta, show ((0 : Nat) : Int) = 0 from rfl, upd_self_of hi,
      upd_self_of hm, ite_true]
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨j, r, hj, rfl⟩ hg
    have hlen := digMem_length (σ.glob.arrs "mem") ap inv b j
    have hv := digMem_ap (σ.glob.arrs "mem") ap inv b j h0 hlt hinv0 hdis (by omega) hval
    wp_eval [digSt] at hg
    have hjk : j < (Ip4Model.decimal b).length := by
      by_cases hj0 : j = 0
      · omega
      · simp only [hj0, ite_false] at hg
        exact Nat.lt_of_not_le fun h => hg ((decimal_quot b hb j (by omega) (by omega)).2 h)
    wp_steps [digSt, hap, hinv, hlen, hv]
    have hq : 0 ≤ b / 10 ^ j ∧ b / 10 ^ j < 256 := by
      constructor
      · exact Int.ediv_nonneg hb.1 (Int.pow_nonneg (by decide))
      · exact Int.lt_of_le_of_lt (Int.ediv_le_self _ hb.1) hb.2
    have e1 : b / 10 ^ j % 256 = b / 10 ^ j := Int.emod_eq_of_lt hq.1 hq.2
    have e2 : b / 10 ^ j / 10 = b / 10 ^ (j + 1) := by
      rw [Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by decide)), Int.pow_succ]
    have e3 : (48 + b / 10 ^ j % 10) % 256 = 48 + b / 10 ^ j % 10 := by omega
    refine ⟨j + 1, b / 10 ^ j % 10, hjk, ?_⟩
    simp only [digSt, State.updLocal, State.updArr, digMem, e1, e2, e3, Lib.upd_upd_same, Lib.upd_same]
    congr 1
    funext x
    simp only [upd]
    wp_eval [val_add_ofVal]
    have e4 : ((j : Int) + 1) % 256 = ((j + 1 : Nat) : Int) := by omega
    rw [e4]
    by_cases h1 : x = "more" <;> by_cases h2 : x = "i" <;> by_cases h3 : x = "rem" <;> simp_all
  case exit =>
    rintro τ ⟨j, r, hj, rfl⟩ hg
    wp_eval [digSt] at hg
    have hj0 : j ≠ 0 := by intro h; simp [h] at hg
    simp only [hj0, ite_false] at hg
    have : (Ip4Model.decimal b).length ≤ j := (decimal_quot b hb j (by omega) (by omega)).1 hg
    have hjk : j = (Ip4Model.decimal b).length := by omega
    subst hjk
    exact ⟨r, rfl⟩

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

def copyLoop : Cmd :=
  WHILE (V "i_old" !=? 0) (
    ("len_old" ::= V "len" ;;
     "len" ::= V "len" + 1 ;;
     WHEN (BV.sle 32 (V "buflen") (V "len_old")) (
       G "heap_top" ::= V "mark" ;;
       RETURN 0)) ;;
    "mem"⟦V "rp"⟧ ::= A "mem" (V "inv" + V "i") ;;
    "rp" ::= V "rp" + 1 ;;
    "i_old" ::= V "i" ;;
    "i" ::= BV.sub 8 (V "i") 1)

/-- The state after `t` passes of the copy loop. -/
def copySt (σ : State) (D : List Int) (rp0 len0 : Int) (t : Nat) (lo : Int) : State :=
  { glob := { vars := σ.glob.vars,
              arrs := upd σ.glob.arrs "mem" (writeBlock (σ.glob.arrs "mem") rp0 (D.take t)) },
    loc := upd (upd (upd (upd (upd σ.loc "i_old" (D.length - t)) "i" ((D.length - t - 1) % 256))
      "rp" (rp0 + t)) "len" (len0 + t)) "len_old" lo }

theorem copy_loop {F : ProcTable} {Γ : Contracts} (σ : State) (D : List Int) (rp0 len0 inv : Int)
    (hk : 1 ≤ D.length ∧ D.length ≤ 3)
    (hio : σ.loc "i_old" = D.length) (hi : σ.loc "i" = D.length - 1) (hrp : σ.loc "rp" = rp0)
    (hlen : σ.loc "len" = len0) (hinv : σ.loc "inv" = inv)
    (hbl : 16 ≤ σ.loc "buflen" ∧ σ.loc "buflen" < 2147483648) (hroom : 0 ≤ len0 ∧ len0 + D.length ≤ 15)
    (hrp0 : 0 ≤ rp0) (hfit : rp0 + D.length ≤ inv) (hinvlt : inv + 3 ≤ (σ.glob.arrs "mem").length)
    (hD : ∀ j : Nat, j < D.length →
      (σ.glob.arrs "mem")[(inv + j).toNat]?.getD 0 = D[D.length - 1 - j]?.getD 0) :
    WpD F Γ copyLoop (okOnly fun τ => ∃ lo, τ = copySt σ D rp0 len0 D.length lo) σ := by
  wp_while (fun τ => ∃ t lo, t ≤ D.length ∧ τ = copySt σ D rp0 len0 t lo)
  case init =>
    refine ⟨0, σ.loc "len_old", by omega, ?_⟩
    have e1 : (D.length : Int) - ((0 : Nat) : Int) = σ.loc "i_old" := by omega
    have e2 : (σ.loc "i_old" - 1) % 256 = σ.loc "i" := by omega
    have e3 : rp0 + ((0 : Nat) : Int) = σ.loc "rp" := by omega
    have e4 : len0 + ((0 : Nat) : Int) = σ.loc "len" := by omega
    simp only [copySt, List.take_zero, writeBlock_nil (show rp0.toNat ≤ (σ.glob.arrs "mem").length by omega),
      Lib.upd_eta, e1, e2, e3, e4, upd_self_of rfl]
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨t, lo, ht, rfl⟩ hg
    wp_eval [copySt] at hg
    have ht' : t < D.length := by omega
    have hi' : ((D.length : Int) - t - 1) % 256 = (D.length : Int) - t - 1 := by omega
    have hwl := writeBlock_length (M := σ.glob.arrs "mem") (b := rp0) (xs := D.take t)
      (by simp; omega)
    have hv : (writeBlock (σ.glob.arrs "mem") rp0 (D.take t))[(inv + ((D.length : Int) - t - 1)).toNat]?.getD 0
        = D[t]?.getD 0 := by
      rw [getD_writeBlock_out (by simp; omega) (by simp; omega)]
      have := hD (D.length - 1 - t) (by omega)
      rw [show D.length - 1 - (D.length - 1 - t) = t by omega] at this
      rw [← this]; congr 2; omega
    have hb1 := bmod32 (x := σ.loc "buflen") (by omega) (by omega)
    have hb2 := bmod32 (x := len0 + t) (by omega) (by omega)
    wp_step
    wp_step
    wp_step
    wp_step
    refine WpD.ite_false_seq (by wp_eval [copySt, hb1, hb2]; omega) ?_
    wp_steps [copySt, hinv, hi', hwl, hv]
    refine ⟨t + 1, len0 + t, ht', ?_⟩
    simp only [copySt, State.updLocal, State.updArr, Lib.upd_upd_same, Lib.upd_same]
    congr 1
    · congr 2
      rw [Lib.take_succ_getD ht', ← writeBlock_snoc (by simp; omega)]
      congr 1
      simp; omega
    · funext x
      simp only [upd]
      wp_eval [val_sub_ofVal]
      repeat' split
      all_goals (try subst_vars)
      all_goals (first | rfl | omega | (simp_all; done))
  case exit =>
    rintro τ ⟨t, lo, ht, rfl⟩ hg
    wp_eval [copySt] at hg
    have : t = D.length := by omega
    subst this
    exact ⟨lo, rfl⟩

def byteOf (w : Int) (n : Nat) : Int := (wordBytes w).getD n 0

def printed (w : Int) (n : Nat) : List Int :=
  ((wordBytes w).take n).flatMap fun b => Ip4Model.decimal b ++ [46]

theorem byteOf_range (w : Int) {n : Nat} (h : n < 4) : 0 ≤ byteOf w n ∧ byteOf w n < 256 := by
  rcases n with _ | _ | _ | _ | n <;> simp [byteOf, wordBytes] <;> omega

theorem printed_succ (w : Int) {n : Nat} (h : n < 4) :
    printed w (n + 1) = printed w n ++ (Ip4Model.decimal (byteOf w n) ++ [46]) := by
  rcases n with _ | _ | _ | _ | n <;> simp [printed, byteOf, wordBytes] <;> omega

theorem printed_length (w : Int) : ∀ n : Nat, n ≤ 4 → (printed w n).length ≤ 4 * n
  | 0, _ => by simp [printed]
  | n + 1, h => by
      rw [printed_succ w (by omega)]
      have := printed_length w n (by omega)
      have := (decimal_length (byteOf w n)).2
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem printed_four (w : Int) : printed w 4 = Ip4Model.dotted w := by
  simp [printed, Ip4Model.dotted, wordBytes]

theorem dotted_eq (w : Int) : Ip4Model.dotted w = Ip4Model.ip4Text w ++ [46] := by
  have h : Ip4Model.dotted w = (Ip4Model.decimal (w % 256) ++ [46] ++ Ip4Model.decimal (w / 256 % 256)
      ++ [46] ++ Ip4Model.decimal (w / 65536 % 256) ++ [46] ++ Ip4Model.decimal (w / 16777216 % 256))
      ++ [46] := by simp [Ip4Model.dotted, wordBytes]
  unfold Ip4Model.ip4Text
  rw [h, List.dropLast_concat]

theorem decimal_getD (b : Int) (hb : 0 ≤ b ∧ b < 256) (j : Nat)
    (hj : j < (Ip4Model.decimal b).length) :
    (Ip4Model.decimal b)[(Ip4Model.decimal b).length - 1 - j]?.getD 0 = 48 + b / 10 ^ j % 10 := by
  rcases decimal_cases b with ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h⟩ <;> rw [h] at hj ⊢ <;>
    simp only [List.length_cons, List.length_nil] at hj ⊢
  · obtain rfl : j = 0 := by omega
    simp; omega
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp <;> omega

theorem digMem_inv (M : List Int) (ap inv b : Int) (k : Nat) (hap : 0 ≤ ap) (hinv0 : 0 ≤ inv)
    (hdis : ap < inv ∨ inv + 3 ≤ ap) (hk : k ≤ 3) (hlt : inv + 3 ≤ M.length) (j : Nat) (hj : j < k) :
    (digMem M ap inv b k)[(inv + j).toNat]?.getD 0 = 48 + b / 10 ^ j % 10 := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [digMem]
    by_cases hjk : j = k
    · subst hjk
      rw [Lib.getD_set_self (by rw [List.length_set, digMem_length]; omega)]
    · rw [Lib.getD_set_ne (by omega), Lib.getD_set_ne (by omega)]
      exact ih (by omega) (by omega)

theorem digMem_other (M : List Int) (ap inv b : Int) (k : Nat) (a : Nat)
    (hne : a ≠ ap.toNat) (hlo : a < inv.toNat ∨ inv.toNat + k ≤ a) :
    (digMem M ap inv b k)[a]?.getD 0 = M[a]?.getD 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [digMem]
    rw [Lib.getD_set_ne (by omega), Lib.getD_set_ne (by omega)]
    exact ih (by omega)

theorem writeBlock_extend {M P E : List Int} {buf : Int} (hb : 0 ≤ buf)
    (hfit : buf.toNat + P.length + E.length ≤ M.length) (a : Nat) :
    (writeBlock M buf (P ++ E))[a]?.getD 0 =
      if buf.toNat + P.length ≤ a ∧ a < buf.toNat + P.length + E.length
      then E[a - (buf.toNat + P.length)]?.getD 0 else (writeBlock M buf P)[a]?.getD 0 := by
  rw [getD_writeBlock (by simp; omega), getD_writeBlock (by omega)]
  simp only [List.length_append, Lib.getD_append]
  by_cases h1 : buf.toNat + P.length ≤ a ∧ a < buf.toNat + P.length + E.length
  · rw [ifPos (show buf.toNat ≤ a ∧ a < buf.toNat + (P.length + E.length) by omega),
      ifPos h1, ifNeg (show ¬ (a - buf.toNat < P.length) by omega), Nat.sub_sub]
  · rw [ifNeg h1]
    by_cases h2 : buf.toNat ≤ a ∧ a < buf.toNat + P.length
    · rw [ifPos (show buf.toNat ≤ a ∧ a < buf.toNat + (P.length + E.length) by omega), ifPos h2,
        ifPos (show a - buf.toNat < P.length by omega)]
    · rw [ifNeg (show ¬ (buf.toNat ≤ a ∧ a < buf.toNat + (P.length + E.length)) by omega), ifNeg h2]

theorem below_step {M M1 P D : List Int} {buf : Int} (a : Nat) (hb : 0 ≤ buf)
    (hfit : buf.toNat + P.length + D.length + 1 ≤ M.length) (hM1L : M1.length = M.length) :
    ((writeBlock M1 (buf + P.length) D).set (buf + P.length + D.length).toNat 46)[a]?.getD 0 =
      if buf.toNat + P.length ≤ a ∧ a < buf.toNat + P.length + D.length + 1
      then (writeBlock M buf (P ++ (D ++ [46])))[a]?.getD 0 else M1[a]?.getD 0 := by
  have e1 : (buf + P.length).toNat = buf.toNat + P.length := by omega
  have e2 : (buf + P.length + D.length).toNat = buf.toNat + P.length + D.length := by omega
  rw [Lib.getD_set, getD_writeBlock (by omega), getD_writeBlock (by simp; omega), e1, e2]
  rw [writeBlock_length (by omega)]
  simp only [List.length_append, List.length_cons, List.length_nil]
  by_cases h1 : buf.toNat + P.length ≤ a ∧ a < buf.toNat + P.length + D.length + 1
  · rw [ifPos h1, ifPos (show buf.toNat ≤ a ∧ a < buf.toNat + (P.length + (D.length + 0 + 1)) by omega)]
    rw [Lib.getD_append, ifNeg (show ¬ (a - buf.toNat < P.length) by omega), Lib.getD_append]
    by_cases h2 : buf.toNat + P.length + D.length = a
    · rw [ifPos ⟨h2, by omega⟩, ifNeg (by omega)]
      rw [show a - buf.toNat - P.length - D.length = 0 by omega]; rfl
    · rw [ifNeg (by omega), ifPos (show buf.toNat + P.length ≤ a ∧ a < buf.toNat + P.length + D.length by omega),
        ifPos (by omega), Nat.sub_sub]
  · rw [ifNeg h1, ifNeg (by omega), ifNeg (by omega)]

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

def ByteInv (γ : GlobalState) (addr buf buflen : Int) (τ : State) : Prop :=
  ∃ n : Nat, n ≤ 4 ∧ ∃ M' : List Int,
    τ.glob.vars = upd γ.vars "heap_top" (γ.vars "heap_top" + 7) ∧
    τ.glob.arrs = upd γ.arrs "mem" M' ∧
    M'.length = (γ.arrs "mem").length ∧
    (∀ a : Nat, (a : Int) < γ.vars "heap_top" → M'[a]?.getD 0 =
      (writeBlock (γ.arrs "mem") buf (printed ((γ.arrs "mem")[addr.toNat]?.getD 0) n))[a]?.getD 0) ∧
    (∀ j : Nat, n ≤ j → j < 4 →
      M'[(γ.vars "heap_top" + j).toNat]?.getD 0 = byteOf ((γ.arrs "mem")[addr.toNat]?.getD 0) j) ∧
    τ.loc "n" = n ∧ τ.loc "ap" = γ.vars "heap_top" + n ∧
    τ.loc "rp" = buf + (printed ((γ.arrs "mem")[addr.toNat]?.getD 0) n).length ∧
    τ.loc "len" = (printed ((γ.arrs "mem")[addr.toNat]?.getD 0) n).length ∧
    τ.loc "mark" = γ.vars "heap_top" ∧ τ.loc "inv" = γ.vars "heap_top" + 4 ∧
    τ.loc "buf" = buf ∧ τ.loc "buflen" = buflen

set_option maxRecDepth 20000 in
theorem ip4Ntoa_wp : ProcWp GL Ip4Ntoa.contract TL "ip4addr_ntoa_r" := by
  refine ⟨ip4addr_ntoa_r, rfl, ?_⟩
  rintro ⟨γ, vs⟩ hlen hpre
  match vs, hlen with
  | [addr, buf, buflen], hl =>
  clear hl hlen
  simp only [Ip4Ntoa.contract, Ip4Ntoa.spec, ReturnSpec.toContract, Contract.returning] at hpre ⊢
  obtain ⟨⟨ha0, -, hah⟩, ⟨hb0, -, hbh⟩, hbl1, hbl2, hcap, hh0, hh7⟩ := hpre
  simp only [IP4ADDR_STRLEN_MAX, IP4_ADDR_CELLS, memory, Int.ofNat_eq_natCast] at *
  rw [show calleeEntry γ ip4addr_ntoa_r [addr, buf, buflen] =
    ⟨γ, assignParams ["addr", "buf", "buflen"] [addr, buf, buflen]⟩ from rfl]
  simp only [ip4addr_ntoa_r, ip4addr_ntoa_rBody]
  wp_step
  wp_call
  case pre => trivial
  case post =>
  rintro v γ1 h1
  simp only [ArenaAlloc.spec] at h1
  rw [ifNeg (by wp_eval; omega)] at h1
  obtain ⟨rfl, rfl⟩ := h1
  refine WpD.ite_false_seq (by wp_eval; omega) ?_
  wp_step
  wp_call
  case pre => trivial
  case post =>
  rintro v γ2 h2
  simp only [ArenaAlloc.spec] at h2
  rw [ifNeg (by wp_eval [Globals.setVar]; omega)] at h2
  obtain ⟨rfl, rfl⟩ := h2
  simp only [Globals.setVar]
  generalize hM : γ.arrs "mem" = M at *
  generalize hh : γ.vars "heap_top" = h at *
  have haddr : addr.toNat < M.length := by omega
  refine WpD.ite_false_seq (by wp_eval; omega) ?_
  wp_step
  wp_step
  wp_steps [hM, haddr]
  have hw := Lib.getD_set (l := M) (i := 0) (j := 0) (v := 0)  -- placeholder to keep names
  clear hw
  wp_while (ByteInv γ addr buf buflen)
  case init =>
    refine ⟨0, by omega, _, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [State.updLocal, State.updArr, State.updGVar, hh]
      congr 1; omega
    · simp [hM]
    · intro a ha
      rw [hM, hh] at *
      simp only [printed, List.take_zero, List.flatMap_nil, writeBlock_nil (show buf.toNat ≤ M.length by omega)]
      rw [Lib.getD_set_ne (by omega), Lib.getD_set_ne (by omega), Lib.getD_set_ne (by omega),
        Lib.getD_set_ne (by omega)]
    · intro j _ hj
      rw [hM, hh] at *
      have hlt : (h + 3).toNat < M.length := by omega
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        simp only [Lib.getD_set, byteOf, wordBytes, List.length_set] <;> wp_eval <;>
        simp (disch := omega) only [ifPos, ifNeg] <;> omega
    · wp_eval [hh, printed]
      simp
  case guard => intro τ _; exact ⟨_, rfl⟩
  case body =>
    rintro τ ⟨n, hn4, M', hV, hA, hML, hbelow, hcells, hn, hap, hrp, hlen, hmark, hinv, hbuf, hbl⟩ hg
    simp only [hM, hh] at hV hA hML hbelow hcells hap hrp hlen hmark hinv
    generalize hw : M[addr.toNat]?.getD 0 = w at hbelow hcells hrp hlen
    have hmem : τ.glob.arrs "mem" = M' := by rw [hA]; simp [upd]
    wp_eval [hn] at hg
    have hn4' : n < 4 := by omega
    have hpl := printed_length w n (by omega)
    have hb := byteOf_range w hn4'
    have hk := decimal_length (byteOf w n)
    wp_step
    wp_step
    refine WpD.seq_ok (digit_loop _ (h + n) (h + 4) (byteOf w n) (by wp_eval [hap]) (by wp_eval [hinv])
      (by wp_eval) (by wp_eval) hb (by omega) (by wp_eval [hmem]; omega) (by omega)
      (by wp_eval [hmem]; omega) (by omega) (by wp_eval [hmem]; exact hcells n (Nat.le_refl n) hn4'))
      fun τ1 hτ1 => ?_
    obtain ⟨r, hτ1⟩ := hτ1
    have hdm := fun j hj => digMem_inv M' (h + n) (h + 4) (byteOf w n) (Ip4Model.decimal (byteOf w n)).length
      (by omega) (by omega) (by omega) hk.2 (by omega) j hj
    generalize hDdef : Ip4Model.decimal (byteOf w n) = D at hτ1 hk hdm
    generalize hM1def : digMem M' (h + n) (h + 4) (byteOf w n) D.length = M1 at hdm
    have hM1L : M1.length = M.length := by rw [← hM1def, digMem_length, hML]
    have hM1o : ∀ a : Nat, a ≠ (h + n).toNat → a < (h + 4).toNat → M1[a]?.getD 0 = M'[a]?.getD 0 :=
      fun a h1 h2 => by rw [← hM1def]; exact digMem_other _ _ _ _ _ a h1 (Or.inl h2)
    have h1V : τ1.glob.vars = upd γ.vars "heap_top" (h + 7) := by rw [hτ1, ← hV]; rfl
    have h1A : τ1.glob.arrs = upd γ.arrs "mem" M1 := by
      rw [hτ1, ← hM1def]; simp only [digSt, State.updLocal, hmem, hA, Lib.upd_upd_same]
    have h1m : τ1.glob.arrs "mem" = M1 := by rw [h1A]; simp [upd]
    have h1i : τ1.loc "i" = D.length := by rw [hτ1]; wp_eval [digSt]
    have h1rp : τ1.loc "rp" = buf + (printed w n).length := by rw [hτ1]; wp_eval [digSt, hrp]
    have h1len : τ1.loc "len" = (printed w n).length := by rw [hτ1]; wp_eval [digSt, hlen]
    have h1inv : τ1.loc "inv" = h + 4 := by rw [hτ1]; wp_eval [digSt, hinv]
    have h1bl : τ1.loc "buflen" = buflen := by rw [hτ1]; wp_eval [digSt, hbl]
    have h1mark : τ1.loc "mark" = h := by rw [hτ1]; wp_eval [digSt, hmark]
    have h1ap : τ1.loc "ap" = h + n := by rw [hτ1]; wp_eval [digSt, hap]
    have h1n : τ1.loc "n" = n := by rw [hτ1]; wp_eval [digSt, hn]
    have h1buf : τ1.loc "buf" = buf := by rw [hτ1]; wp_eval [digSt, hbuf]
    clear hτ1
    wp_step
    wp_step
    wp_step
    refine WpD.seq_ok (copy_loop _ D (buf + (printed w n).length)
      (printed w n).length (h + 4) hk (by wp_eval [h1i]) (by wp_eval [val_sub_ofVal, h1i]; omega)
      (by wp_eval [h1rp]) (by wp_eval [h1len]) (by wp_eval [h1inv])
      (by wp_eval [h1bl]; omega) (by omega) (by omega) (by omega)
      (by wp_eval [h1m]; omega) ?_) fun τ2 hτ2 => ?_
    · intro j hj
      wp_eval [h1m]
      rw [hdm j hj, ← hDdef, decimal_getD _ hb j (by rw [hDdef]; exact hj)]
    obtain ⟨lo, hτ2⟩ := hτ2
    have hfitk : buf + (printed w n).length + D.length < M.length := by omega
    generalize hM2def : writeBlock M1 (buf + (printed w n).length) D = M2
    have hM2L : M2.length = M.length := by
      rw [← hM2def, writeBlock_length (by omega), hM1L]
    have h2V : τ2.glob.vars = upd γ.vars "heap_top" (h + 7) := by rw [hτ2, ← h1V]; rfl
    have h2A : τ2.glob.arrs = upd γ.arrs "mem" M2 := by
      rw [hτ2, ← hM2def]; simp only [copySt, State.updLocal, h1m, h1A, Lib.upd_upd_same, List.take_length]
    have h2m : τ2.glob.arrs "mem" = M2 := by rw [h2A]; simp [upd]
    have h2rp : τ2.loc "rp" = buf + (printed w n).length + D.length := by rw [hτ2]; wp_eval [copySt]
    have h2len : τ2.loc "len" = (printed w n).length + D.length := by rw [hτ2]; wp_eval [copySt]
    have h2bl : τ2.loc "buflen" = buflen := by rw [hτ2]; wp_eval [copySt, h1bl]
    have h2mark : τ2.loc "mark" = h := by rw [hτ2]; wp_eval [copySt, h1mark]
    have h2ap : τ2.loc "ap" = h + n := by rw [hτ2]; wp_eval [copySt, h1ap]
    have h2n : τ2.loc "n" = n := by rw [hτ2]; wp_eval [copySt, h1n]
    have h2inv : τ2.loc "inv" = h + 4 := by rw [hτ2]; wp_eval [copySt, h1inv]
    have h2buf : τ2.loc "buf" = buf := by rw [hτ2]; wp_eval [copySt, h1buf]
    clear hτ2
    wp_step
    wp_step
    wp_step
    wp_step
    refine WpD.ite_false_seq (by
      wp_eval [h2bl, h2len, bmod32 (x := buflen) (by omega) (by omega),
        bmod32 (x := ((printed w n).length : Int) + D.length) (by omega) (by omega)]
      omega) ?_
    wp_step
    refine WpD.store_seq (by wp_value [h2rp]) rfl (by omega) (by wp_eval [h2m]; omega) ?_
    wp_steps
    have hps := printed_succ w hn4'
    rw [hDdef] at hps
    refine ⟨n + 1, by omega, M2.set (buf + (printed w n).length + D.length).toNat 46, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [State.updLocal, State.updArr]; rw [hh]; exact h2V
    · simp only [State.updLocal, State.updArr, h2A, Lib.upd_upd_same, Lib.upd_same]
    · simp [hM, hM2L]
    · intro a ha
      rw [hh] at ha
      rw [hM, hw, hps, ← hM2def, below_step a hb0 (by omega) hM1L]
      by_cases ha1 : buf.toNat + (printed w n).length ≤ a ∧ a < buf.toNat + (printed w n).length + D.length + 1
      · rw [ifPos ha1]
      · rw [ifNeg ha1, hM1o a (by omega) (by omega), hbelow a ha,
          writeBlock_extend hb0 (by simp; omega), ifNeg (by simp; omega)]
    · intro j hj1 hj2
      rw [hh, hM, hw]
      rw [Lib.getD_set_ne (by omega), ← hM2def, getD_writeBlock_out (by omega) (by omega),
        hM1o _ (by omega) (by omega)]
      exact hcells j (by omega) hj2
    · wp_eval [h2n, h2ap, h2rp, h2len, h2mark, h2inv, h2buf, h2bl, hh, hM, hw, hps, val_add_ofVal]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  case exit =>
    rintro τ ⟨n, hn4, M', hV, hA, hML, hbelow, hcells, hn, hap, hrp, hlen, hmark, hinv, hbuf, hbl⟩ hg
    simp only [hM, hh] at hV hA hML hbelow hcells hap hrp hlen hmark hinv
    generalize hw : M[addr.toNat]?.getD 0 = w at hbelow hcells hrp hlen
    have hmem : τ.glob.arrs "mem" = M' := by rw [hA]; simp [upd]
    wp_eval [hn] at hg
    obtain rfl : n = 4 := by omega
    rw [printed_four, dotted_eq] at hbelow hrp hlen
    have htl := (ip4Text_text w).1
    simp only [List.length_append, List.length_cons, List.length_nil] at hrp hlen
    wp_step
    refine WpD.store_seq (by wp_value [hrp]) rfl (by omega) (by wp_eval [hmem]; omega) ?_
    wp_steps
    refine ⟨by wp_eval [hbuf], M'.set (buf + (Ip4Model.ip4Text w).length).toNat 0, ?_, ?_⟩
    · have e : (buf + (((Ip4Model.ip4Text w).length + 1 : Nat) : Int) - 1).toNat =
          (buf + ((Ip4Model.ip4Text w).length : Int)).toNat := by omega
      have hmk : upd τ.loc "rp" (τ.loc "rp" - 1) "mark" = γ.vars "heap_top" := by simp [upd, hmark, hh]
      simp only [State.updLocal, State.updArr, State.updGVar, withMemory, Globals.putArr, hmem, hA, hV,
        hmk, Lib.upd_upd_same, e, Lib.upd_eta]
    · have hcell : cell γ addr = w := by
        rw [← hw, ← hM]; simp [cell, memory]
      rw [hcell]
      refine ⟨by rw [List.length_set, hML, writeBlock_length (by simp; omega)], fun a ha => ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Lib.getD_set]
      by_cases ha1 : (buf + ((Ip4Model.ip4Text w).length : Int)).toNat = a
      · rw [ifPos ⟨ha1, by omega⟩, getD_writeBlock (by simp; omega), ifPos (by simp; omega)]
        rw [Lib.getD_append, ifNeg (by omega), show a - buf.toNat - (Ip4Model.ip4Text w).length = 0 by omega]
        rfl
      · rw [ifNeg (by omega), hbelow a ha, writeBlock_extend hb0 (by simp; omega),
          writeBlock_extend hb0 (by simp; omega), ifNeg (by simp; omega), ifNeg (by simp; omega)]

theorem lwip_ip4addr_ntoa_r_ok :
    LHL.WP.ProcWp (specContracts Lwip.Specs.library.table Lwip.Specs.contractTable) Lwip.IntermediateSpecs.Ip4Ntoa.contract Lwip.Specs.library.table "ip4addr_ntoa_r" :=
  ip4Ntoa_wp
