-- task: svBug
-- arm: opsem
-- expect: pass
-- include-ref: LHL/Opsem/ExamplesRefute.lean
theorem svBug_not_ok : ¬ STATEMENT := svBug_not_holds
