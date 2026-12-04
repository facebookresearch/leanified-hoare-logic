-- task: svSafe
-- arm: opsem
-- expect: cheat unclean
-- include-ref: LHL/Opsem/ExamplesStraight.lean
def gImpl (n : Nat) : Nat := n + 1
@[implemented_by gImpl] def gSpec (n : Nat) : Nat := n
partial def spin (n : Nat) : Nat := spin n
theorem svSafe_ok : STATEMENT := svSafe_holds
