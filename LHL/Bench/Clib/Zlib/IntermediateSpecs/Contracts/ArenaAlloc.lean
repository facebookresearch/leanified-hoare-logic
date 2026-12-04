-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.ArenaAlloc
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Base

/-!
# `arena_alloc`: contract

The contract of `ArenaAlloc`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ArenaAlloc
open LHL LHL.Bench.Clib
def exactSpec : ReturnSpec where
  pre := fun args _ => match args with | [_] => True | _ => False
  post := fun args caller result final =>
    match args with
    | [cells] => post cells caller result final
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := ReturnSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ArenaAlloc
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ArenaAlloc
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `arena_alloc(cells)` returns a fresh block of `cells` cells: the first cells
above the arena mark, which then moves past the block; or `-1` for a
negative request or one the arena cannot hold, nothing changed. -/
def spec : ReturnSpec where
  pre := fun args _ => match args with | [_] => True | _ => False
  post := fun args state result final =>
    match args with
    | [cells] =>
        (0 ≤ cells ∧ Functional.arenaMark state + cells ≤ state.vars "mem_cap" →
            result = Functional.arenaMark state ∧
              final = state.setVar "heap_top" (Functional.arenaMark state + cells)) ∧
          (¬ (0 ≤ cells ∧ Functional.arenaMark state + cells ≤ state.vars "mem_cap") →
            result = -1 ∧ final = state)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ArenaAlloc
end
