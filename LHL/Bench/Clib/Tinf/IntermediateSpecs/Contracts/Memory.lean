-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.IntermediateSpecs.Models.Meaning

/-!
# Contracts of the arena procedures of `CLib/Memory.lean` that tinf calls

Both exact: the final state is a function of the initial one.
-/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
namespace ArenaReset

/-- `arena_reset(first_free)`. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [firstFree] => 1 ≤ firstFree ∧ firstFree ≤ state.vars "mem_cap"
    | _ => False
  post := fun args state final =>
    match args with
    | [firstFree] => final = state.setVar "heap_top" firstFree
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end ArenaReset

namespace ArenaAlloc

/-- `arena_alloc(cells)`: the old `heap_top`, bumped, or `-1` with nothing changed. -/
def spec : ReturnSpec where
  pre := fun args _ => match args with | [_] => True | _ => False
  post := fun args state result final =>
    match args with
    | [cells] =>
        if cells < 0 ∨ state.vars "mem_cap" < state.vars "heap_top" + cells then
          result = -1 ∧ final = state
        else
          result = state.vars "heap_top" ∧
            final = state.setVar "heap_top" (state.vars "heap_top" + cells)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ArenaAlloc

end LHL.Bench.Clib.Tinf.IntermediateSpecs
