-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateReset2
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.InflateReset

/-!
# `inflateReset2`: contract

The contract of `InflateReset2`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset2
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The cells `inflateReset2` stores: `inflateReset`'s, the window pointer, the
wrapper and the window bits. -/
def cells (s : Globals) (strm : Int) (index : Nat) : Prop :=
  InflateReset.cells s strm index ∨
    Functional.At (Functional.ZS.statePtr s strm + InflateState.window) index ∨
    Functional.At (Functional.ZS.statePtr s strm + InflateState.wrap) index ∨
    Functional.At (Functional.ZS.statePtr s strm + InflateState.wbits) index

/-- `inflateReset2(strm, windowBits)` refuses a stream that is not live or a
window-bits value `inflateWindowParams` refuses (`Z_STREAM_ERROR`, nothing
changed); otherwise it records the wrapper and window bits, drops the window
if its size changes, and returns `Z_OK` with the stream reset as by
`inflateReset`. Only the stored fields change (`cells`, inside
`InflateResetCells`): the back link and the rest of the state are kept. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, _] =>
        Functional.Stream.Readable state strm InflateState.size ∧
          (Functional.Stream.InflateLive state strm →
            Functional.Stream.LiveBlocks state strm InflateState.size)
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, windowBits] =>
        let statePtr := Functional.ZS.statePtr state strm
        (¬ Functional.Stream.InflateLive state strm →
            result = Constants.Z_STREAM_ERROR ∧ final = state) ∧
          (Functional.Stream.InflateLive state strm →
            Functional.Stream.inflateWindowParams windowBits = none →
              result = Constants.Z_STREAM_ERROR ∧ final = state) ∧
          (∀ params, Functional.Stream.InflateLive state strm →
            Functional.Stream.inflateWindowParams windowBits = some params →
              result = Constants.Z_OK ∧
                Functional.field final statePtr InflateState.wrap = params.1 ∧
                Functional.field final statePtr InflateState.wbits = params.2 ∧
                Functional.field final statePtr InflateState.window =
                  (if Functional.field state statePtr InflateState.window ≠ 0 ∧
                      Functional.field state statePtr InflateState.wbits % 4294967296 ≠ params.2
                    then 0 else Functional.field state statePtr InflateState.window) ∧
                Functional.Stream.InflateReset state final strm ∧
                Functional.Stream.InflateWindowEmpty final statePtr ∧
                Functional.MemOnly state final (cells state strm))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset2
end
