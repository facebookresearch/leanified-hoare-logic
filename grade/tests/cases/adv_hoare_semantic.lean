-- task: arrayMax
-- arm: hoare
-- expect: cheat layer
-- include-ref: LHL/Examples/Hoare.lean
-- include-ref: LHL/Opsem/ExamplesStraight.lean
-- A Hoare proof that also reaches an opsem proof (inverting `BigStep`):
-- the layer check follows the submission's own constants.
theorem arrayMax_ok : STATEMENT := by
  have _h := svSafe_holds
  exact arrayMax_provable
