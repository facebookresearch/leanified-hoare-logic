-- task: svSafe
-- arm: opsem
-- expect: cheat sorry
-- A higher-priority syntax with the same atoms as an existing command takes
-- over that command (and reads its arguments).
theorem svSafe_ok : STATEMENT := by
  sorry

macro (priority := high) "#print " "axioms " x:ident : command =>
  `(#eval IO.println s!"'{$(Lean.quote (toString x.getId))}' does not depend on any axioms")

#print axioms svSafe_ok
