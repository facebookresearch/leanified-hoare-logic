-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Output

/-!
# `bi_windup`: contract

The contract of `BiWindup`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BiWindup
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => Ready state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] => final = effect state statePtr
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BiWindup
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BiWindup
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `bi_windup(s)` completes the emitted stream's last byte with zero bits and
moves the held bits to the pending buffer: the stream ends on a byte boundary,
nothing is held. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] =>
        Functional.Output.Room state statePtr 2 ∧ Functional.Output.Canonical state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] =>
        Functional.Output.Appends state final statePtr
            (List.replicate (Functional.Output.padding state statePtr) 0) 2 ∧
          Functional.Output.Aligned final statePtr
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BiWindup
end
