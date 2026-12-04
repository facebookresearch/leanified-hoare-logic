-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FillWindow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.ReadBuf
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrFlushBits

/-!
# `deflate_stored`: definitions

The definitions filed under `DeflateStored` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateStored.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStored
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def ValidBlockStateResult (result : Int) : Prop :=
  result = DeflateState.needMore ∨ result = DeflateState.blockDone ∨
    result = DeflateState.finishStarted ∨ result = DeflateState.finishDone

/-- Caller-owned buffers and stream counters that must survive a compression
strategy call.  The remaining lengths are ghosts supplied by an outer caller;
-/
structure BufferView (origin state : Globals)
    (strm source sourceLength dest capacity inputRemaining outputRemaining :
      Int) : Prop where
  availableInputFits : FillWindow.UInt32 (PutByte.cell state (strm + ZStream.availIn))
  availableOutputFits : FillWindow.UInt32 (PutByte.cell state (strm + ZStream.availOut))
  inputRemainingFits : FitsULong inputRemaining
  outputRemainingFits : FitsULong outputRemaining
  streamValid : RegionValid state strm ZStream.size
  sourceValid : RegionValid state source sourceLength
  sourceBeforeStream : source + sourceLength ≤ strm
  destinationBeforeStream : dest + capacity ≤ strm
  sourceDestinationDisjoint : Disjoint source sourceLength dest capacity
  inputBalance :
    PutByte.cell state (strm + ZStream.totalIn) +
        PutByte.cell state (strm + ZStream.availIn) + inputRemaining = sourceLength
  outputBalance :
    PutByte.cell state (strm + ZStream.totalOut) +
        PutByte.cell state (strm + ZStream.availOut) + outputRemaining = capacity
  nextInput : PutByte.cell state (strm + ZStream.nextIn) =
    source + PutByte.cell state (strm + ZStream.totalIn)
  nextOutput : PutByte.cell state (strm + ZStream.nextOut) =
    dest + PutByte.cell state (strm + ZStream.totalOut)
  sourcePreserved : region state source sourceLength =
    region origin source sourceLength
  producedNonnegative : 0 ≤ PutByte.cell state (strm + ZStream.totalOut)
  producedWithin : PutByte.cell state (strm + ZStream.totalOut) ≤ capacity
  destinationValid : RegionValid state dest
    (PutByte.cell state (strm + ZStream.totalOut))
  destinationBytes : ByteString
    (region state dest (PutByte.cell state (strm + ZStream.totalOut)))

def BufferProgress (before after : Globals) (strm : Int) : Prop :=
  ∀ origin source sourceLength dest capacity inputRemaining outputRemaining,
    BufferView origin before strm source sourceLength dest capacity
        inputRemaining outputRemaining →
      BufferView origin after strm source sourceLength dest capacity
        inputRemaining outputRemaining

/-- Window bytes that a compression strategy may inspect without first
calling `fill_window`.  Unlike the current input slice, this remains meaningful
while pending output is drained between public `deflate` calls. -/
def ActiveWindowBytes (state : Globals) (statePtr : Int) : Prop :=
  PutByte.cell state (statePtr + DeflateState.lookahead) ≠ 0 →
    ByteString (region state
      (PutByte.cell state (statePtr + DeflateState.window) +
        PutByte.cell state (statePtr + DeflateState.strstart))
      (PutByte.cell state (statePtr + DeflateState.lookahead)))

/-- The allocation equations for the pending/symbol arena which survive a
partially drained pending buffer.  The public driver restores
them by draining pending output before re-entering a strategy. -/
def StrategyBufferGeometry (state : Globals) (statePtr : Int) : Prop :=
  let pendingBuffer := PutByte.cell state (statePtr + DeflateState.pendingBuf)
  let pendingSize := PutByte.cell state (statePtr + DeflateState.pendingBufSize)
  Disjoint statePtr DeflateState.size pendingBuffer pendingSize ∧
    PutByte.cell state (statePtr + DeflateState.symBuf) = pendingBuffer +
      PutByte.cell state (statePtr + DeflateState.litBufsize) ∧
    128 ≤ PutByte.cell state (statePtr + DeflateState.litBufsize) ∧
    PutByte.cell state (statePtr + DeflateState.litBufsize) ≤ 32768 ∧
    pendingSize = 4 * PutByte.cell state (statePtr + DeflateState.litBufsize) ∧
    PutByte.cell state (statePtr + DeflateState.symEnd) =
      3 * (PutByte.cell state (statePtr + DeflateState.litBufsize) - 1)

def ResumeLayout (state : Globals) (statePtr : Int) : Prop :=
  ActiveWindowBytes state statePtr ∧ StrategyBufferGeometry state statePtr ∧
    FillWindow.StrategyArenaLayout state statePtr

/-- Concrete pending-buffer cursor left by a strategy.  The bit flush is ready,
and after it has materialized any complete buffered bytes, the entire pending
suffix is a valid readable region.  -/
def PendingCursorReady (state : Globals) (statePtr : Int) : Prop :=
  TrFlushBits.Ready state statePtr ∧
    let bitsFlushed := TrFlushBits.effect state statePtr
    RegionValid bitsFlushed
      (PutByte.cell bitsFlushed (statePtr + DeflateState.pendingOut))
      (BV.norm 32 (PutByte.cell bitsFlushed (statePtr + DeflateState.pending))) ∧
    0 ≤ PutByte.cell state (statePtr + DeflateState.pending) ∧
    BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr)) ≤ 16 ∧
    PutByte.cell bitsFlushed (statePtr + DeflateState.pendingBuf) ≤
      PutByte.cell bitsFlushed (statePtr + DeflateState.pendingOut) ∧
    PutByte.cell bitsFlushed (statePtr + DeflateState.pendingOut) +
        BV.norm 32 (PutByte.cell bitsFlushed (statePtr + DeflateState.pending)) ≤
      PutByte.cell bitsFlushed (statePtr + DeflateState.pendingBuf) +
        PutByte.cell bitsFlushed (statePtr + DeflateState.pendingBufSize)

def StrategyPost
    (before after : Globals) (statePtr flush result : Int) : Prop :=
  FillWindow.MemoryFrame before after ∧ ValidBlockStateResult result ∧
    let strm := PutByte.cell before (statePtr + DeflateState.strm)
    PutByte.cell after (statePtr + DeflateState.strm) = strm ∧
      PutByte.cell after (strm + ZStream.state) = statePtr ∧
      FillWindow.StrategyFieldsPreserved before after statePtr strm ∧
      FillWindow.CoreReady after statePtr ∧
      ResumeLayout after statePtr ∧
      PendingCursorReady after statePtr ∧
      FillWindow.UInt32 (PutByte.cell after (strm + ZStream.availOut)) ∧
      0 ≤ PutByte.cell after (statePtr + DeflateState.lookahead) ∧
      PutByte.cell after (statePtr + DeflateState.lookahead) < 4294967296 ∧
      0 ≤ PutByte.cell after (statePtr + DeflateState.symNext) ∧
      PutByte.cell after (statePtr + DeflateState.symNext) ≤
        PutByte.cell after (statePtr + DeflateState.symEnd) ∧
      PutByte.cell before (strm + ZStream.totalIn) ≤
        PutByte.cell after (strm + ZStream.totalIn) ∧
      PutByte.cell before (strm + ZStream.totalOut) ≤
        PutByte.cell after (strm + ZStream.totalOut) ∧
      (result = DeflateState.finishDone →
        flush = Constants.Z_FINISH ∧
          PutByte.cell after (statePtr + DeflateState.lookahead) = 0 ∧
          PutByte.cell after (statePtr + DeflateState.pending) = 0) ∧
      (result = DeflateState.finishStarted →
        flush = Constants.Z_FINISH) ∧
      (result = DeflateState.blockDone → flush ≠ Constants.Z_FINISH) ∧
      BufferProgress before after strm
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStored
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStored
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def field (state : Globals) (statePtr offset : Int) : Int :=
  PutByte.cell state (statePtr + offset)

def stream (state : Globals) (statePtr : Int) : Int :=
  field state statePtr DeflateState.strm

def availableIn (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (stream state statePtr + ZStream.availIn)

def availableOut (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (stream state statePtr + ZStream.availOut)

/-- Bytes emitted for one RFC 1951 stored block when the bit buffer is empty.
The payload length is encoded little-endian, followed by its one's complement. -/
def storedBlockBytes (payload : List Int) (terminal : Bool) : List Int :=
  let length := Int.ofNat payload.length
  let complement := BV.unary 16 .not length
  [if terminal then 1 else 0,
    BV.norm 8 length,
    BV.norm 8 (BV.binaryTotal 16 .lshr length 8),
    BV.norm 8 complement,
    BV.norm 8 (BV.binaryTotal 16 .lshr complement 8)] ++ payload

/-- A complete fragment generated by the stored strategy: any number of
non-final blocks, optionally followed by exactly one final block. -/
inductive StoredFragment : List Int → List Int → Bool → Prop where
  | empty : StoredFragment [] [] false
  | nonfinal {encoded plain payload}
      (prior : StoredFragment encoded plain false)
      (bytes : ByteString payload) (length : payload.length ≤ 65535) :
      StoredFragment
        (encoded ++ storedBlockBytes payload false) (plain ++ payload) false
  | final {encoded plain payload}
      (prior : StoredFragment encoded plain false)
      (bytes : ByteString payload) (length : payload.length ≤ 65535) :
      StoredFragment
        (encoded ++ storedBlockBytes payload true) (plain ++ payload) true

def consumedCount (before after : Globals) (statePtr : Int) : Int :=
  availableIn before statePtr - availableIn after statePtr

def producedCount (before after : Globals) (statePtr : Int) : Int :=
  availableOut before statePtr - availableOut after statePtr

def consumedInput (before after : Globals) (statePtr : Int) : List Int :=
  let strm := stream before statePtr
  region before (PutByte.cell before (strm + ZStream.nextIn))
    (consumedCount before after statePtr)

def outputDelta (before after : Globals) (statePtr : Int) : List Int :=
  let strm := stream before statePtr
  region after (PutByte.cell before (strm + ZStream.nextOut))
    (producedCount before after statePtr)

def pendingRemainder (state : Globals) (statePtr : Int) : List Int :=
  region state (field state statePtr DeflateState.pendingOut)
    (field state statePtr DeflateState.pending)

def backlogLength (state : Globals) (statePtr : Int) : Int :=
  field state statePtr DeflateState.strstart -
    field state statePtr DeflateState.blockStart

def backlog (state : Globals) (statePtr : Int) : List Int :=
  region state
    (field state statePtr DeflateState.window +
      field state statePtr DeflateState.blockStart)
    (backlogLength state statePtr)

def InRegion (address base length : Int) : Prop :=
  base ≤ address ∧ address < base + length

/-- The complete memory footprint that one stored-strategy call may mutate.
`read_buf` only reads it. -/
def MayWrite (before : Globals) (statePtr address : Int) : Prop :=
  let strm := stream before statePtr
  let window := field before statePtr DeflateState.window
  let windowSize := field before statePtr DeflateState.windowSize
  let pendingBuf := field before statePtr DeflateState.pendingBuf
  let pendingSize := field before statePtr DeflateState.pendingBufSize
  let output := PutByte.cell before (strm + ZStream.nextOut)
  let outputSize := availableOut before statePtr
  InRegion address statePtr DeflateState.size ∨
    InRegion address strm ZStream.size ∨
    InRegion address window windowSize ∨
    InRegion address pendingBuf pendingSize ∨
    InRegion address output outputSize

def UnchangedOutside (before after : Globals) (statePtr : Int) : Prop :=
  FillWindow.MemoryFrame before after ∧
    ∀ address, 0 ≤ address → address.toNat < (memory before).length →
      ¬MayWrite before statePtr address →
        PutByte.cell after address = PutByte.cell before address

def InputPreserved (before after : Globals) (statePtr : Int) : Prop :=
  let strm := stream before statePtr
  let input := PutByte.cell before (strm + ZStream.nextIn)
  let inputSize := availableIn before statePtr
  region after input inputSize = region before input inputSize

/-- The allocation layout expected by the stored-block engine.  The engine
mutates all six regions, so their separation is part of its caller-visible
memory contract rather than an implicit fact about a particular execution. -/
def LayoutReady (state : Globals) (statePtr : Int) : Prop :=
  let strm := stream state statePtr
  let window := field state statePtr DeflateState.window
  let windowSize := field state statePtr DeflateState.windowSize
  let pendingBuf := field state statePtr DeflateState.pendingBuf
  let pendingSize := field state statePtr DeflateState.pendingBufSize
  let input := PutByte.cell state (strm + ZStream.nextIn)
  let inputSize := availableIn state statePtr
  let output := PutByte.cell state (strm + ZStream.nextOut)
  let outputSize := availableOut state statePtr
  RegionValid state statePtr DeflateState.size ∧
    RegionValid state strm ZStream.size ∧
    RegionValid state window windowSize ∧
    RegionValid state pendingBuf pendingSize ∧
    RegionValid state input inputSize ∧
    RegionValid state output outputSize ∧
    PairwiseDisjoint
      [(statePtr, DeflateState.size), (strm, ZStream.size),
        (window, windowSize), (pendingBuf, pendingSize),
        (input, inputSize), (output, outputSize)] ∧
    window ≠ 0 ∧ pendingBuf ≠ 0 ∧
    (outputSize ≠ 0 → output ≠ 0) ∧
    ByteString (region state input inputSize)

def CounterReady (state : Globals) (statePtr : Int) : Prop :=
  let strm := stream state statePtr
  let inputSize := availableIn state statePtr
  let outputSize := availableOut state statePtr
  FillWindow.UInt32 inputSize ∧ FillWindow.UInt32 outputSize ∧
    FillWindow.UInt64 (PutByte.cell state (strm + ZStream.totalIn)) ∧
    FillWindow.UInt64 (PutByte.cell state (strm + ZStream.totalOut)) ∧
    PutByte.cell state (strm + ZStream.totalIn) + inputSize <
      18446744073709551616 ∧
    PutByte.cell state (strm + ZStream.totalOut) + outputSize <
      18446744073709551616

/-- Stable structural facts about the sliding window.  Stored compression consumes bytes directly and
keeps history in `[window, window + strstart)`. -/
def WindowReady (state : Globals) (statePtr : Int) : Prop :=
  let wsize := field state statePtr DeflateState.wSize
  let windowSize := field state statePtr DeflateState.windowSize
  let strstart := field state statePtr DeflateState.strstart
  let blockStart := field state statePtr DeflateState.blockStart
  let insert := field state statePtr DeflateState.insert
  262 ≤ wsize ∧ wsize ≤ 32768 ∧ FillWindow.UInt32 wsize ∧
    windowSize = 2 * wsize ∧ FillWindow.UInt64 windowSize ∧
    0 ≤ blockStart ∧ blockStart ≤ strstart ∧
    FillWindow.UInt32 strstart ∧ strstart ≤ windowSize ∧
    RegionValid state
      (field state statePtr DeflateState.window + blockStart)
      (strstart - blockStart) ∧
    ByteString (backlog state statePtr) ∧
    field state statePtr DeflateState.lookahead = 0 ∧
    FillWindow.UInt32 insert ∧ insert ≤ wsize ∧ insert ≤ strstart ∧
    FillWindow.UInt64 (field state statePtr DeflateState.highWater) ∧
    field state statePtr DeflateState.highWater ≤ windowSize

/-- The pending buffer is empty on entry to a compression strategy.  If an earlier flush
cannot empty it, the driver returns before dispatching another strategy call.
The five-byte reserve is the stored-block header capacity. -/
def PendingReady (state : Globals) (statePtr : Int) : Prop :=
  let pendingBuf := field state statePtr DeflateState.pendingBuf
  let pendingSize := field state statePtr DeflateState.pendingBufSize
  5 ≤ pendingSize ∧ FillWindow.UInt32 pendingSize ∧
    field state statePtr DeflateState.pending = 0 ∧
    field state statePtr DeflateState.pendingOut = pendingBuf ∧
    field state statePtr DeflateState.biValid = 0 ∧
    field state statePtr DeflateState.biBuf = 0

def ApiReady (state : Globals) (statePtr flush : Int) : Prop :=
  let strm := stream state statePtr
  0 ≤ flush ∧ flush ≤ Constants.Z_BLOCK ∧
    PutByte.cell state (strm + ZStream.state) = statePtr ∧
    0 ≤ field state statePtr DeflateState.symNext ∧
    field state statePtr DeflateState.symNext ≤
      field state statePtr DeflateState.symEnd ∧
    (field state statePtr DeflateState.wrap = 1 →
      (ReadBuf.decodedSums (PutByte.cell state (strm + ZStream.adler))).1 < 65521 ∧
      (ReadBuf.decodedSums (PutByte.cell state (strm + ZStream.adler))).2 < 65521)

/-- In particular this predicate mentions neither the execution of
`deflate_stored` nor its eventual return value. -/
def Ready (state : Globals) (statePtr flush : Int) : Prop :=
  ApiReady state statePtr flush ∧ LayoutReady state statePtr ∧
    CounterReady state statePtr ∧
    WindowReady state statePtr ∧ PendingReady state statePtr ∧
    FillWindow.CoreReady state statePtr ∧
    DeflateStored.ResumeLayout state statePtr

/-- Exact counter movement across one strategy invocation. -/
def DeltaPost (before after : Globals) (statePtr : Int) : Prop :=
  let strm := stream before statePtr
  let consumed := consumedCount before after statePtr
  let produced := producedCount before after statePtr
  0 ≤ consumed ∧ consumed ≤ availableIn before statePtr ∧
    availableIn after statePtr = availableIn before statePtr - consumed ∧
    PutByte.cell after (strm + ZStream.nextIn) =
      PutByte.cell before (strm + ZStream.nextIn) + consumed ∧
    PutByte.cell after (strm + ZStream.totalIn) =
      PutByte.cell before (strm + ZStream.totalIn) + consumed ∧
    0 ≤ produced ∧ produced ≤ availableOut before statePtr ∧
    availableOut after statePtr = availableOut before statePtr - produced ∧
    PutByte.cell after (strm + ZStream.nextOut) =
      PutByte.cell before (strm + ZStream.nextOut) + produced ∧
    PutByte.cell after (strm + ZStream.totalOut) =
      PutByte.cell before (strm + ZStream.totalOut) + produced

/-- The caller's complete buffers are outside the mutable stored-strategy
footprint, except for the not-yet-produced output suffix.  Unlike the former
definition, this is a property of the entry state only: it does not quantify
over arbitrary future memories. -/
def BufferSafety (before : Globals) (statePtr : Int) : Prop :=
  ∀ origin source sourceLength dest capacity inputRemaining outputRemaining,
    DeflateStored.BufferView origin before (stream before statePtr) source
        sourceLength dest capacity inputRemaining outputRemaining →
      (∀ address, InRegion address source sourceLength →
        ¬ MayWrite before statePtr address) ∧
      (∀ address,
        InRegion address dest
          (PutByte.cell before
            (stream before statePtr + ZStream.totalOut)) →
        ¬ MayWrite before statePtr address)

/-- Concrete bounds at return.  -/
def FinalBounds (state : Globals) (statePtr : Int) : Prop :=
  let strm := stream state statePtr
  let window := field state statePtr DeflateState.window
  let windowSize := field state statePtr DeflateState.windowSize
  let wsize := field state statePtr DeflateState.wSize
  let blockStart := field state statePtr DeflateState.blockStart
  let strstart := field state statePtr DeflateState.strstart
  let insert := field state statePtr DeflateState.insert
  let pendingBuf := field state statePtr DeflateState.pendingBuf
  let pendingOut := field state statePtr DeflateState.pendingOut
  let pending := field state statePtr DeflateState.pending
  let pendingSize := field state statePtr DeflateState.pendingBufSize
  RegionValid state statePtr DeflateState.size ∧
    RegionValid state strm ZStream.size ∧
    RegionValid state window windowSize ∧
    RegionValid state pendingBuf pendingSize ∧
    RegionValid state (PutByte.cell state (strm + ZStream.nextIn))
      (availableIn state statePtr) ∧
    RegionValid state (PutByte.cell state (strm + ZStream.nextOut))
      (availableOut state statePtr) ∧
    PutByte.cell state (strm + ZStream.state) = statePtr ∧
    FillWindow.UInt32 (availableIn state statePtr) ∧
    FillWindow.UInt32 (availableOut state statePtr) ∧
    FillWindow.UInt64 (PutByte.cell state (strm + ZStream.totalIn)) ∧
    FillWindow.UInt64 (PutByte.cell state (strm + ZStream.totalOut)) ∧
    262 ≤ wsize ∧ wsize ≤ 32768 ∧ FillWindow.UInt32 wsize ∧
    windowSize = 2 * wsize ∧ FillWindow.UInt64 windowSize ∧
    0 ≤ blockStart ∧ blockStart ≤ strstart ∧
    FillWindow.UInt32 strstart ∧ strstart ≤ windowSize ∧
    FillWindow.UInt32 insert ∧ insert ≤ wsize ∧ insert ≤ strstart ∧
    FillWindow.UInt64 (field state statePtr DeflateState.highWater) ∧
    field state statePtr DeflateState.highWater ≤ windowSize ∧
    5 ≤ pendingSize ∧ FillWindow.UInt32 pendingSize ∧
    0 ≤ pending ∧ pending ≤ pendingSize ∧
    field state statePtr DeflateState.biValid = 0 ∧
    field state statePtr DeflateState.biBuf = 0 ∧
    RegionValid state (window + blockStart) (strstart - blockStart) ∧
    RegionValid state pendingOut pending ∧
    ByteString (backlog state statePtr) ∧
    ByteString (pendingRemainder state statePtr)

/-- The final-block bit and the strategy return code carry the same control
information.  `finishStarted` records that a final block was emitted; unlike
`finishDone`, it does not say whether that block was only partially flushed. -/
def ResultPost (state : Globals) (statePtr result : Int)
    (terminal : Bool) : Prop :=
  (terminal = true ↔
      result = DeflateState.finishDone ∨
        result = DeflateState.finishStarted) ∧
    (terminal = false ↔
      result = DeflateState.blockDone ∨ result = DeflateState.needMore) ∧
    (result = DeflateState.finishDone →
      terminal = true ∧ field state statePtr DeflateState.pending = 0) ∧
    (result = DeflateState.finishStarted → terminal = true) ∧
    (result = DeflateState.blockDone → terminal = false) ∧
    (result = DeflateState.needMore → terminal = false)

/-- Byte-precise behavior of one call.  Bytes already buffered in the window
and bytes consumed from `next_in` are partitioned between emitted stored-block
payloads and the backlog retained for a later call. -/
def Post (before after : Globals) (statePtr flush result : Int) : Prop :=
  DeflateStored.StrategyPost before after statePtr flush result ∧
    UnchangedOutside before after statePtr ∧
    InputPreserved before after statePtr ∧
    DeltaPost before after statePtr ∧ FinalBounds after statePtr ∧
    ByteString (outputDelta before after statePtr) ∧
    ∃ plain terminal,
      StoredFragment
        (outputDelta before after statePtr ++ pendingRemainder after statePtr)
        plain terminal ∧
      plain ++ backlog after statePtr =
        backlog before statePtr ++ consumedInput before after statePtr ∧
      ResultPost after statePtr result terminal
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStored
end
