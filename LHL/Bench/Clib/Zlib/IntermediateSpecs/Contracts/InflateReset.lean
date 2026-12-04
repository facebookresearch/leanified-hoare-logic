-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateReset
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.InflateResetKeep

/-!
# `inflateReset`: contract

The contract of `InflateReset`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The cells `inflateReset` stores: `InflateResetKeep.cells` and the three
window sizes. -/
def cells (s : Globals) (strm : Int) (index : Nat) : Prop :=
  InflateResetKeep.cells s strm index ∨
    Functional.At (Functional.ZS.statePtr s strm + InflateState.wsize) index ∨
    Functional.At (Functional.ZS.statePtr s strm + InflateState.whave) index ∨
    Functional.At (Functional.ZS.statePtr s strm + InflateState.wnext) index

/-- `inflateReset(strm)` refuses a stream that is not live (`Z_STREAM_ERROR`,
nothing changed); otherwise it returns `Z_OK` with the stream ready for a new
stream and its window emptied (the allocation kept). Only the stored fields
change (`cells`, inside `InflateResetCells`): the window pointer, the window
bits, the wrapper and the back link are kept. -/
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
              Functional.Stream.InflateWindowEmpty final (Functional.ZS.statePtr state strm) ∧
              Functional.MemOnly state final (cells state strm))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset
end
