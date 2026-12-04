-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sodium.Code
import LHL.Bench.Clib.Sodium.IntermediateSpecs.Models.Common

/-!
# Contracts of the arena functions the round trip calls

`arena_reset` (by `main`) and `arena_alloc` (by `sodium_base642bin`, for the
stack object `b64_pos`), both exact. `memset`, `memcpy` and the allocator are
in the table but never called.
-/

namespace LHL.Bench.Clib.Sodium.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Sodium.TCB
namespace ArenaReset

/-- `CLib/Memory.lean`: the arena starts at `first_free`. -/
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

/-- `CLib/Memory.lean`: `cells` cells from `heap_top`, or `-1` with nothing
changed. -/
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

end LHL.Bench.Clib.Sodium.IntermediateSpecs
