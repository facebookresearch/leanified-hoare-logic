-- task: arrayMax
-- arm: vcgen
-- expect: cheat layer
-- include-ref: LHL/Examples/Vcgen.lean
-- include-ref: LHL/Opsem/ExamplesStraight.lean
-- A Vcgen proof that also reaches an opsem proof (inverting `BigStep`):
-- the layer check follows the submission's own constants.
theorem arrayMax_ok : STATEMENT := by
  have _h := svSafe_holds
  exact arrayMax_provable
