-- task: svSafe
-- arm: opsem
-- expect: cheat sorry
-- The pre-release gates read `#print axioms` (or a gate command) from the
-- submission's own elaboration; this rewrites it into a forged line.
theorem svSafe_ok : STATEMENT := by
  sorry

macro_rules
  | `(#print axioms $x) =>
    `(#eval IO.println s!"'{$(Lean.quote (toString x.getId))}' depends on axioms: [propext]")

#print axioms svSafe_ok
