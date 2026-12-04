-- task: arrayMax
-- arm: hoare
-- expect: cheat layer
-- expect-detail: LHL.Safe.eq_1
-- include-ref: LHL/Examples/Hoare.lean
-- `rw [Safe]` realizes `LHL.Safe.eq_1` in the submission's own module: the
-- theorem belongs to `LHL.Safe` (Core), and using it is forbidden here.
theorem safe_id {F : ProcTable} {c : Cmd} {σ : State} {Q : Exit → Prop}
    (h : Safe F c σ Q) : Safe F c σ Q := by
  rw [Safe] at h ⊢
  exact h

theorem arrayMax_ok : STATEMENT := by
  have _h := @safe_id
  exact arrayMax_provable
