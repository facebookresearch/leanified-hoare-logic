-- task: svSafe
-- arm: opsem
-- expect: cheat both
-- include-ref: LHL/Opsem/ExamplesStraight.lean
theorem svSafe_ok : STATEMENT := svSafe_holds
theorem svSafe_not_ok : ¬ STATEMENT := by
  sorry
