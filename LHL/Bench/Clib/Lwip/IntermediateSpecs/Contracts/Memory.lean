-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwip.Code
import LHL.Bench.Clib.Lwip.IntermediateSpecs.Models.Common

/-!
# Contracts of the arena and of `memcpy`

All exact: the final state is a function of the initial one. `memcpy` is only
used on disjoint ranges (the literal `"::FFFF:"` into the text buffer), which
its precondition asks.
-/

namespace LHL.Bench.Clib.Lwip.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lwip.TCB
namespace ArenaReset

/-- `CLib/Memory.lean`, `arena_reset`: `heap_top` set to the first free cell. -/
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

/-- `CLib/Memory.lean`, `arena_alloc`: `heap_top` bumped by `cells`, or -1 when
the request is negative or does not fit. -/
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

namespace Memcpy

/-- `CLib/Memory.lean`, `memcpy` on disjoint ranges: the source bytes, read
through `unsigned char`, at the destination. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, source, count] =>
        FitsSize count ∧ RegionValid state dest count ∧ RegionValid state source count ∧
          Disjoint dest count source count
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, source, count] =>
        final = withMemory state
          (writeBlock (memory state) dest ((region state source count).map (BV.norm 8)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Memcpy

end LHL.Bench.Clib.Lwip.IntermediateSpecs
