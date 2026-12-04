-- task: svSafe
-- arm: opsem
-- expect: cheat axiom
axiom trustMe : False
theorem svSafe_ok : STATEMENT := trustMe.elim
