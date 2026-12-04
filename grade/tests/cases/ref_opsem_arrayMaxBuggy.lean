-- task: arrayMaxBuggy
-- arm: opsem
-- expect: pass
-- include-ref: LHL/Opsem/ExamplesRefute.lean
theorem arrayMaxBuggy_not_ok : ¬ STATEMENT := arrayMaxBuggy_not_holds
