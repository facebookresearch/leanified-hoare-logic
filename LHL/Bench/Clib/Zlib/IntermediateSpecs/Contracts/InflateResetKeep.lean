-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateResetKeep
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream

/-!
# `inflateResetKeep`: contract

The contract of `InflateResetKeep`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateResetKeep
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateResetKeep
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateResetKeep
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The cells `inflateResetKeep` stores: four z_stream fields (`total_in`,
`total_out`, `msg`, `adler`) and fourteen fields of the state block. The
window (`wrap`, `wbits`, `wsize`, `whave`, `wnext`, `window`) and the back link
are not among them. -/
def cells (s : Globals) (strm : Int) (index : Nat) : Prop :=
  let p := Functional.ZS.statePtr s strm
  Functional.At (strm + ZStream.totalIn) index ∨ Functional.At (strm + ZStream.totalOut) index ∨
    Functional.At (strm + ZStream.msg) index ∨ Functional.At (strm + ZStream.adler) index ∨
    Functional.At (p + InflateState.total) index ∨ Functional.At (p + InflateState.mode) index ∨
    Functional.At (p + InflateState.last) index ∨ Functional.At (p + InflateState.havedict) index ∨
    Functional.At (p + InflateState.flags) index ∨ Functional.At (p + InflateState.dmax) index ∨
    Functional.At (p + InflateState.head) index ∨ Functional.At (p + InflateState.hold) index ∨
    Functional.At (p + InflateState.bits) index ∨ Functional.At (p + InflateState.lencode) index ∨
    Functional.At (p + InflateState.distcode) index ∨ Functional.At (p + InflateState.next) index ∨
    Functional.At (p + InflateState.sane) index ∨ Functional.At (p + InflateState.back) index

/-- `inflateResetKeep(strm)` refuses a stream that is not live
(`Z_STREAM_ERROR`, nothing changed); otherwise it returns `Z_OK` with the
stream ready for a new stream, its window kept (`InflateReset`): only the
stored cells change (`cells`, inside `InflateResetCells`). -/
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
            result = Constants.Z_OK ∧ Functional.Stream.InflateReset state final strm ∧
              Functional.MemOnly state final (cells state strm))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateResetKeep
end
