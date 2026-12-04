-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutShort
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Output

/-!
# `put_short`: contract

The contract of `PutShort`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShort
open LHL LHL.Bench.Clib
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShort
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShort
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `put_short(s, w)` appends the 16-bit value `w` to the pending output, least
significant byte first; nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, _] => Functional.Output.Room state statePtr 2
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, value] =>
        Functional.Output.AppendsBytes state final statePtr (Functional.le16 value)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShort
end
