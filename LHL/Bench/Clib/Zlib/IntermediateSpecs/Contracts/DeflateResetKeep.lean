-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateResetKeep
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream

/-!
# `deflateResetKeep`: contract

The contract of `DeflateResetKeep`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateResetKeep
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateResetKeep
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateResetKeep
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The cells `deflateResetKeep` changes: the z_stream's counters, message,
data type and checksum; the state's status, pending pointer and count, wrapper
flag and last flush; and what `_tr_init` resets (the block statistics, the bit
buffer and the three tree descriptors). The rest of the state block (the
parameters, the buffers' addresses and sizes, the match state) is kept. -/
def resetCells (state : Globals) (strm : Int) (index : Nat) : Prop :=
  Functional.At (strm + ZStream.totalIn) index ∨ Functional.At (strm + ZStream.totalOut) index ∨
    Functional.At (strm + ZStream.msg) index ∨ Functional.At (strm + ZStream.dataType) index ∨
    Functional.At (strm + ZStream.adler) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.status) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.pendingOut) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.pending) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.wrap) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.lastFlush) index ∨
    Functional.Huffman.BlockStatCells (Functional.ZS.statePtr state strm) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.biBuf) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.biValid) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.lDesc) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.dDesc) index ∨
    Functional.At (Functional.ZS.statePtr state strm + DeflateState.blDesc) index

/-- `deflateResetKeep(strm)` refuses a stream that is not live
(`Z_STREAM_ERROR`, nothing changed); otherwise it returns `Z_OK` with the
stream at the start of a new stream, its allocation kept (`DeflateReset`);
only the reset cells change (`resetCells`, within `DeflateResetCells`). -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm] =>
        Functional.Stream.Readable state strm DeflateState.size ∧
          (Functional.Stream.DeflateLive state strm → Functional.Stream.LiveBlocks state strm DeflateState.size)
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm] =>
        (¬ Functional.Stream.DeflateLive state strm →
            result = Constants.Z_STREAM_ERROR ∧ final = state) ∧
          (Functional.Stream.DeflateLive state strm →
            result = Constants.Z_OK ∧ Functional.Stream.DeflateReset state final strm ∧
              Functional.MemOnly state final (resetCells state strm))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateResetKeep
end
