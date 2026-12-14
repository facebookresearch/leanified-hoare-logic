-- task: arrayMax
-- arm: hoare
-- expect: pass
-- include-ref: LHL/Examples/Hoare.lean
-- Realizes equation lemmas of evaluation (`LHL.evalExpr.eq_*`) in the
-- submission's module: they belong to Core, allowed in every arm.
theorem eval_lit (σ : State) (n : Int) : evalExpr (.lit n) σ = .ok n := by
  simp [evalExpr]

theorem arrayMax_ok : STATEMENT := by
  have _h := eval_lit
  exact arrayMax_provable
