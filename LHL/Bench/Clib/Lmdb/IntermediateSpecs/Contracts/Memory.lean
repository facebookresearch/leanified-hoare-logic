-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lmdb.Code
import LHL.Bench.Clib.Lmdb.IntermediateSpecs.Models.Common

/-!
# Contracts of the arena, `malloc`, `free`, `realloc_sized`, `cellcpy`

The procedures of `CLib/Memory.lean` the claim reaches. All exact: the final
state is a function of the initial one. `cellcpy` is only used on disjoint
ranges, which its precondition asks; `realloc_sized` copies from a block below
`heap_top` into the fresh one, which its precondition asks.
-/

namespace LHL.Bench.Clib.Lmdb.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lmdb.TCB
namespace ArenaReset

/-- `arena_reset(first_free)`: `heap_top = first_free`. -/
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

/-- `arena_alloc(cells)`: the old `heap_top` and `cells` more cells taken, or
`-1` and nothing changed. -/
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

namespace Malloc

/-- `malloc(size)` in cells: the old `heap_top`, or null (0) and nothing
changed. A non-negative `heap_top` makes the two apart from a block at 0. -/
def spec : ReturnSpec where
  pre := fun args state => match args with | [_] => 0 ≤ state.vars "heap_top" | _ => False
  post := fun args state result final =>
    match args with
    | [size] =>
        if size < 0 ∨ state.vars "mem_cap" < state.vars "heap_top" + size then
          result = 0 ∧ final = state
        else
          result = state.vars "heap_top" ∧
            final = state.setVar "heap_top" (state.vars "heap_top" + size)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Malloc

namespace Free

/-- `free(ptr)`: nothing. -/
def spec : VoidSpec where
  pre := fun args _ => match args with | [_] => True | _ => False
  post := fun args state final =>
    match args with
    | [_] => final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Free

namespace Cellcpy

/-- `cellcpy(dest, src, n)` on disjoint valid ranges: the `n` source cells
written at `dest`. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, source, count] =>
        RegionValid state dest count ∧ RegionValid state source count ∧
          Disjoint dest count source count
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, source, count] =>
        final = withMemory state (writeBlock (memory state) dest (region state source count))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Cellcpy

namespace ReallocSized

/-- `realloc_sized(ptr, old, size)`: a fresh block of `size` cells at the old
`heap_top` holding the first `min old size` cells of the block at `ptr` (none
when `ptr` is not positive), or null and nothing changed when the arena is
exhausted. The old block lies below `heap_top`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [ptr, old, size] =>
        state.vars "mem_cap" = Int.ofNat (memory state).length ∧ 1 ≤ state.vars "heap_top" ∧
          0 ≤ old ∧ 0 ≤ size ∧
          (0 < ptr → RegionValid state ptr (min old size) ∧
            ptr + min old size ≤ state.vars "heap_top")
    | _ => False
  post := fun args state result final =>
    match args with
    | [ptr, old, size] =>
        let top := state.vars "heap_top"
        if state.vars "mem_cap" < top + size then
          result = 0 ∧ final = state
        else
          result = top ∧
            final = withMemory (state.setVar "heap_top" (top + size))
              (if 0 < ptr then writeBlock (memory state) top (region state ptr (min old size))
               else memory state)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ReallocSized

end LHL.Bench.Clib.Lmdb.IntermediateSpecs
