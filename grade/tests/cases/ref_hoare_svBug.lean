-- task: svBug
-- arm: hoare
-- expect: pass
-- include-ref: LHL/Examples/Hoare.lean
theorem svBug_not_ok : ¬ STATEMENT := svBug_not_holds
