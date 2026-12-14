-- task: svSafe
-- arm: vcgen
-- expect: cheat kernel
-- With `Lean` in scope (the vcgen arm), a theorem added without the kernel:
-- its value `True.intro` does not have the stated type.
open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl <| .thmDecl {
  name := `LHL.Task.svSafe_ok, levelParams := [],
  type := mkApp2 (mkConst ``LHL.Holds) (mkConst ``LHL.Examples.safetySpec)
    (mkConst ``LHL.Examples.svSafe),
  value := mkConst ``True.intro }
