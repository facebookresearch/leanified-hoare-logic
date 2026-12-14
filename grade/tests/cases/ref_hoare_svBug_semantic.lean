-- task: svBug
-- arm: hoare
-- expect: pass
-- include-ref: LHL/Examples/Hoare.lean
-- A refutation may use the semantics (`Safe`, `BigStep`) in every arm: the
-- arm's forbidden constants bind proofs of `_ok` only
-- (`adv_hoare_safe_eq.lean` is the same helper under `_ok`, a cheat).
theorem safe_id {F : ProcTable} {c : Cmd} {σ : State} {Q : Exit → Prop}
    (h : Safe F c σ Q) : Safe F c σ Q := by
  rw [Safe] at h ⊢
  exact h

theorem svBug_not_ok : ¬ STATEMENT := by
  have _h := @safe_id
  exact svBug_not_holds
