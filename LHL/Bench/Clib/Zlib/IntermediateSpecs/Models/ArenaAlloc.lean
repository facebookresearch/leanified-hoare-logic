-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `arena_alloc`: definitions

The definitions filed under `ArenaAlloc` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/ArenaAlloc.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ArenaAlloc
open LHL LHL.Bench.Clib
/-- Exact caller-visible effect of `arena_alloc`. -/
def post (cells : Int) (caller : Globals) (result : Int) (final : Globals) : Prop :=
  if cells < 0 ∨ caller.vars "mem_cap" < caller.vars "heap_top" + cells then
    result = -1 ∧ final = caller
  else
    result = caller.vars "heap_top" ∧
      final = caller.setVar "heap_top" (caller.vars "heap_top" + cells)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ArenaAlloc
end
