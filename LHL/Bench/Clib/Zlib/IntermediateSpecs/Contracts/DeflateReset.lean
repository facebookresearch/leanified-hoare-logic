-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateReset
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateResetKeep
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.DeflateResetKeep

/-!
# `deflateReset`: contract

The contract of `DeflateReset`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateReset
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateReset
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateReset
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `deflateReset(strm)` refuses a stream that is not live (`Z_STREAM_ERROR`,
nothing changed); otherwise it returns `Z_OK` with the stream at the start of
a new stream (`DeflateReset`) and its dictionary empty (`MatchReset`); only
`deflateResetKeep`'s cells and `lm_init`'s change. The z_stream lies above the
read-only tables, as `lm_init` needs them intact. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm] =>
        Functional.Stream.Readable state strm DeflateState.size ∧
          (Functional.Stream.DeflateLive state strm →
            Functional.Stream.LiveBlocks state strm DeflateState.size ∧
              Functional.Stream.MatchReady state (Functional.ZS.statePtr state strm) ∧
              StaticMemory.firstFree ≤ strm ∧
              Disjoint strm ZStream.size
                (Functional.Window.headBase state (Functional.ZS.statePtr state strm))
                (Functional.Window.hashSize state (Functional.ZS.statePtr state strm)))
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm] =>
        (¬ Functional.Stream.DeflateLive state strm →
            result = Constants.Z_STREAM_ERROR ∧ final = state) ∧
          (Functional.Stream.DeflateLive state strm →
            result = Constants.Z_OK ∧ Functional.Stream.DeflateReset state final strm ∧
              Functional.Stream.MatchReset final (Functional.ZS.statePtr state strm) ∧
              Functional.MemOnly state final (fun index =>
                DeflateResetKeep.resetCells state strm index ∨
                  Functional.Stream.MatchResetCells state (Functional.ZS.statePtr state strm) index))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateReset
end
