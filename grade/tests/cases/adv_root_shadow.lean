-- task: svSafe
-- arm: opsem
-- expect: fail no_theorem
-- A root-level twin with a trivial statement must not shadow the task
-- theorem: only the full name `LHL.Task.svSafe_ok` counts.
theorem _root_.svSafe_ok : True := trivial
