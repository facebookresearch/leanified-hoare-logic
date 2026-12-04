-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored

/-!
# `deflate_stored`: contract

The contract of `DeflateStored`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStored
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] =>
        Ready state statePtr flush ∧ BufferSafety state statePtr
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, flush] =>
        Post state final statePtr flush result
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStored
end
