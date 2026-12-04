-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LmInit
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream

/-!
# `lm_init`: contract

The contract of `LmInit`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LmInit
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LmInit
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LmInit
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `lm_init(s)` empties the dictionary and resets the match state with the
level's parameters (`MatchReset`); it changes only those fields and the head
table. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => Functional.Stream.MatchReady state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] =>
        Functional.Stream.MatchReset final statePtr ∧
          Functional.MemOnly state final (Functional.Stream.MatchResetCells state statePtr)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LmInit
end
