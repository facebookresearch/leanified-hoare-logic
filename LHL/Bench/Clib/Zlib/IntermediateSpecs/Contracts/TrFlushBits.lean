-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrFlushBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Output

/-!
# `tr_flush_bits`: contract

The contract of `TrFlushBits`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBits
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBits
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBits
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `_tr_flush_bits(s)` moves the whole bytes of the bit buffer to the pending
buffer: the emitted stream is unchanged and fewer than eight bits stay held. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] =>
        Functional.Output.Room state statePtr 2 ∧ Functional.Output.Canonical state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] =>
        Functional.Output.Appends state final statePtr [] 2 ∧
          Functional.Output.bitCount final statePtr < 8
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBits
end
