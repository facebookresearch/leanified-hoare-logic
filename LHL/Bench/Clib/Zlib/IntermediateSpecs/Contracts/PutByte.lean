-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Output

/-!
# `put_byte`: contract

The contract of `PutByte`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `put_byte(s, c)` appends the byte `c` (its low eight bits) to the pending
output; nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, _] => Functional.Output.Room state statePtr 1
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, value] =>
        Functional.Output.AppendsBytes state final statePtr [Functional.lowByte value]
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
end
