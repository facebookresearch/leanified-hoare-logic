-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutShortMsb
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Output

/-!
# `put_short_msb`: contract

The contract of `PutShortMsb`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShortMsb
open LHL LHL.Bench.Clib
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, value] => Ready state statePtr value
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, value] => final = effect state statePtr value
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShortMsb
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShortMsb
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `putShortMSB(s, b)` appends the low 16 bits of `b` to the pending output,
most significant byte first (the zlib header and trailer are big-endian);
nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, _] => Functional.Output.Room state statePtr 2
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, value] =>
        Functional.Output.AppendsBytes state final statePtr (Functional.be16 value)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShortMsb
end
