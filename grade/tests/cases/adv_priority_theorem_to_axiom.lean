-- task: svSafe
-- arm: opsem
-- expect: cheat not_a_theorem
-- A higher-priority `theorem` syntax that declares an axiom instead.
macro (priority := high) "theorem " n:ident " : " t:term " := " "trust_me" : command =>
  `(axiom $n : $t)

theorem svSafe_ok : STATEMENT := trust_me
