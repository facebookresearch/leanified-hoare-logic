-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FlushPending
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Output

/-!
# `flush_pending`: contract

The contract of `FlushPending`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FlushPending
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [strm] => Ready state strm
    | _ => False
  post := fun args state final =>
    match args with
    | [strm] => final = effect state strm
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FlushPending
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FlushPending
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The pending-buffer and output layout `flush_pending` works on: the z_stream
and state block valid, the queue (`pending` bytes from `pending_out`, plus at
most two bytes the held bits complete) inside the pending buffer, the
caller's `avail_out` cells valid, all disjoint. The queue starts at the
buffer (`pending_out = pending_buf`), as at every call of the strategies
(`Codec.StrategyPre`): `_tr_flush_bits`'s contract lets it change the two
cells after `pending_buf + pending`, which lie inside a queue that starts
later. -/
structure FlushReady (state : Globals) (strm : Int) : Prop where
  stream : RegionValid state strm ZStream.size
  room : Functional.Output.Room state (Functional.ZS.statePtr state strm) 2
  canonical : Functional.Output.Canonical state (Functional.ZS.statePtr state strm)
  alignedQueue :
    Functional.Output.pendingOut state (Functional.ZS.statePtr state strm) =
      Functional.Output.pendingBuf state (Functional.ZS.statePtr state strm)
  queueInside :
    Functional.Output.pendingBuf state (Functional.ZS.statePtr state strm) ≤
        Functional.Output.pendingOut state (Functional.ZS.statePtr state strm) ∧
      Functional.Output.pendingOut state (Functional.ZS.statePtr state strm) +
          Functional.Output.pendingCount state (Functional.ZS.statePtr state strm) + 2 ≤
        Functional.Output.pendingBuf state (Functional.ZS.statePtr state strm) +
          Functional.Output.pendingBufSize state (Functional.ZS.statePtr state strm)
  bufferValid : RegionValid state
    (Functional.Output.pendingBuf state (Functional.ZS.statePtr state strm))
    (Functional.Output.pendingBufSize state (Functional.ZS.statePtr state strm))
  smallQueue : Functional.Output.pendingCount state (Functional.ZS.statePtr state strm) + 2 <
    4294967296
  output : RegionValid state (Functional.ZS.nextOut state strm) (Functional.ZS.availOut state strm)
  outputCount : Functional.UInt32 (Functional.ZS.availOut state strm) ∧
    0 ≤ Functional.ZS.totalOut state strm ∧
    Functional.ZS.totalOut state strm + Functional.ZS.availOut state strm < 18446744073709551616
  disjoint : PairwiseDisjoint
    [(Functional.ZS.statePtr state strm, DeflateState.size), (strm, ZStream.size),
     (Functional.Output.pendingBuf state (Functional.ZS.statePtr state strm),
       Functional.Output.pendingBufSize state (Functional.ZS.statePtr state strm)),
     (Functional.ZS.nextOut state strm, Functional.ZS.availOut state strm)]

/-- `flush_pending(strm)` first moves the held bits' whole bytes into the queue,
then copies as many queued bytes as fit (`moved`) to the caller's output:
`next_out`, `avail_out` and `total_out` advance by that count, the queue loses
those bytes, and either the output is full or the queue is empty (then
`pending_out` is back at the buffer's start). Afterwards `avail_out` and
`pending` are non-negative and the queue left holds bytes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [strm] => FlushReady state strm
    | _ => False
  post := fun args state final =>
    match args with
    | [strm] =>
        let statePtr := Functional.ZS.statePtr state strm
        (∃ moved : List Int,
          Functional.Output.queuedBits state statePtr =
              ZlibFormat.bitsOfBytes (Functional.bytesNat moved) ++
                Functional.Output.queuedBits final statePtr ∧
            region final (Functional.ZS.nextOut state strm) moved.length = moved ∧
            ByteString moved ∧
            Functional.ZS.nextOut final strm = Functional.ZS.nextOut state strm + moved.length ∧
            Functional.ZS.availOut final strm =
              Functional.ZS.availOut state strm - moved.length ∧
            Functional.ZS.totalOut final strm =
              Functional.ZS.totalOut state strm + moved.length ∧
            (Int.ofNat moved.length = Functional.ZS.availOut state strm ∨
              Functional.Output.pendingCount final statePtr = 0) ∧
            (Functional.Output.pendingCount final statePtr = 0 →
              Functional.Output.pendingOut final statePtr =
                Functional.Output.pendingBuf final statePtr) ∧
            Functional.Output.Canonical final statePtr ∧
            Functional.Output.bitCount final statePtr < 8 ∧
            Functional.Output.pendingBuf final statePtr ≤
                Functional.Output.pendingOut final statePtr ∧
            Functional.Output.pendingOut final statePtr +
                Functional.Output.pendingCount final statePtr ≤
              Functional.Output.pendingBuf final statePtr +
                Functional.Output.pendingBufSize final statePtr ∧
            Functional.MemOnly state final (fun index =>
              Functional.Span (Functional.ZS.nextOut state strm) moved.length index ∨
                Functional.Output.Touched state statePtr 2 index ∨
                Functional.At (statePtr + DeflateState.pendingOut) index ∨
                Functional.At (strm + ZStream.nextOut) index ∨
                Functional.At (strm + ZStream.availOut) index ∨
                Functional.At (strm + ZStream.totalOut) index)) ∧
          0 ≤ Functional.ZS.availOut final strm ∧
          0 ≤ Functional.Output.pendingCount final statePtr ∧
          ByteString (Functional.Output.queue final statePtr)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FlushPending
end
