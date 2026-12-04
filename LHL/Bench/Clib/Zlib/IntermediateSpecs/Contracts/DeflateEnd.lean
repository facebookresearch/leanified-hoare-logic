-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateEnd
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream

/-!
# `deflateEnd`: contract

The contract of `DeflateEnd`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateEnd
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
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateEnd
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateEnd
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `deflateEnd(strm)` refuses a stream that is not live (`Z_STREAM_ERROR`,
nothing changed); otherwise it detaches the state (`strm->state = Z_NULL`) and
returns `Z_DATA_ERROR` if the stream was still busy (data discarded), else
`Z_OK`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm] =>
        Functional.Stream.Readable state strm DeflateState.size ∧
          (Functional.Stream.DeflateLive state strm →
            Functional.Stream.LiveBlocks state strm DeflateState.size)
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm] =>
        (¬ Functional.Stream.DeflateLive state strm →
            result = Constants.Z_STREAM_ERROR ∧ final = state) ∧
          (Functional.Stream.DeflateLive state strm →
            Functional.ZS.statePtr final strm = 0 ∧
              (result = Constants.Z_DATA_ERROR ↔
                Functional.field state (Functional.ZS.statePtr state strm) DeflateState.status =
                  DeflateState.BUSY_STATE) ∧
              (result = Constants.Z_OK ∨ result = Constants.Z_DATA_ERROR) ∧
              Functional.MemOnly state final (Functional.At (strm + ZStream.state)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateEnd
end
