-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateEnd
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream

/-!
# `inflateEnd`: contract

The contract of `InflateEnd`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateEnd
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm] => Ready state strm
    | _ => False
  post := fun args state returned final =>
    match args with
    | [strm] => returned = result state strm ∧ final = effect state strm
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := ReturnSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateEnd
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateEnd
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `inflateEnd(strm)` refuses a stream that is not live (`Z_STREAM_ERROR`,
nothing changed); otherwise it detaches the state (`strm->state = Z_NULL`)
and returns `Z_OK`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm] =>
        Functional.Stream.Readable state strm InflateState.size ∧
          (Functional.Stream.InflateLive state strm →
            Functional.Stream.LiveBlocks state strm InflateState.size)
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm] =>
        (¬ Functional.Stream.InflateLive state strm →
            result = Constants.Z_STREAM_ERROR ∧ final = state) ∧
          (Functional.Stream.InflateLive state strm →
            result = Constants.Z_OK ∧ Functional.ZS.statePtr final strm = 0 ∧
              Functional.MemOnly state final (Functional.At (strm + ZStream.state)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateEnd
end
