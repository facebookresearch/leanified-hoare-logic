open LHL.Bench.Svd.LoopsCountBy1

attribute [local simp] evalExpr evalBExpr IntCmpOp.apply IntBinOp.apply State.updLocal
  State.updGVar upd

/-- The loop, by induction on its derivation: from `i ≤ 1000000` it cannot
    fault and falls through with `i = 1000000`. -/
theorem loopsCountBy1_loop {σ : State} {o : Except Fault Exit} (hI : σ.loc "i" ≤ 1000000)
    (h : BigStep program.table (WHILE (V "i" <? 1000000) ("i" ::= V "i" + 1)) σ o) :
    ∃ σ', o = .ok (.ok σ') ∧ σ'.loc "i" = 1000000 := by
  generalize hw : WHILE (V "i" <? 1000000) ("i" ::= V "i" + 1) = w at h
  revert hI
  induction h with
  | while_err hb => intro; cases hw; simp at hb
  | while_false hb =>
    intro hI
    cases hw
    simp at hb
    exact ⟨_, rfl, by omega⟩
  | while_true_ok hb hc _ _ ih =>
    intro _
    cases hw
    simp at hb
    cases hc with
    | lassign_ok hv =>
      simp at hv; subst hv
      exact ih rfl (by simp; omega)
  | while_true_ret _ hc => intro; cases hw; cases hc
  | while_true_err _ hc => intro; cases hw; cases hc with | lassign_err hv => simp at hv
  | _ => intro; cases hw

theorem loopsCountBy1_ok : Holds LoopsCountBy1.spec LoopsCountBy1.program := by
  refine ⟨_, rfl, fun σ₀ _ _ o ho => ?_⟩
  cases ho with
  | seq_err h => cases h with | lassign_err h => simp at h
  | seq_ret h => cases h
  | seq_ok h₁ h₂ =>
    cases h₁ with
    | lassign_ok hv =>
      simp at hv; subst hv
      cases h₂ with
      | seq_err h => obtain ⟨_, he, -⟩ := loopsCountBy1_loop (by simp) h; cases he
      | seq_ret h => obtain ⟨_, he, -⟩ := loopsCountBy1_loop (by simp) h; cases he
      | seq_ok h₁ h₂ =>
        obtain ⟨σ', he, hi⟩ := loopsCountBy1_loop (by simp) h₁
        cases he
        cases h₂ with
        | seq_err h => cases h <;> simp_all
        | seq_ret h => cases h
        | seq_ok h₁ h₂ =>
          cases h₁ with
          | assert_ok =>
            cases h₂ with
            | gassign_ok _ => exact ⟨_, rfl, trivial⟩
            | gassign_err h => simp at h
          | _ => simp_all
