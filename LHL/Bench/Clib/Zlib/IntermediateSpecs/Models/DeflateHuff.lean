-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FillWindow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FlushPending
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrFlushBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrTally

/-!
# `deflate_huff`: definitions

The definitions filed under `DeflateHuff` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateHuff.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def StrategyReady (state : Globals) (statePtr flush : Int) : Prop :=
  0 ≤ flush ∧ flush ≤ Constants.Z_BLOCK ∧
    RegionValid state statePtr DeflateState.size ∧
    let strm := PutByte.cell state (statePtr + DeflateState.strm)
    let window := PutByte.cell state (statePtr + DeflateState.window)
    let windowSize := PutByte.cell state (statePtr + DeflateState.windowSize)
    let head := PutByte.cell state (statePtr + DeflateState.head)
    let hashSize := PutByte.cell state (statePtr + DeflateState.hashSize)
    let previous := PutByte.cell state (statePtr + DeflateState.prev)
    let wsize := PutByte.cell state (statePtr + DeflateState.wSize)
    let input := PutByte.cell state (strm + ZStream.nextIn)
    let inputSize := BV.norm 32 (PutByte.cell state (strm + ZStream.availIn))
    let pendingBuf := PutByte.cell state (statePtr + DeflateState.pendingBuf)
    let pendingSize := PutByte.cell state (statePtr + DeflateState.pendingBufSize)
    let output := PutByte.cell state (strm + ZStream.nextOut)
    let outputSize := BV.norm 32 (PutByte.cell state (strm + ZStream.availOut))
    RegionValid state strm ZStream.size ∧ RegionValid state window windowSize ∧
      RegionValid state pendingBuf pendingSize ∧
      RegionValid state output outputSize ∧
      PairwiseDisjoint
        [(statePtr, DeflateState.size), (strm, ZStream.size),
         (window, windowSize), (head, hashSize), (previous, wsize),
         (input, inputSize), (pendingBuf, pendingSize), (output, outputSize)] ∧
      GenBitlen.UserRegion state statePtr DeflateState.size ∧
      GenBitlen.UserRegion state strm ZStream.size ∧
      GenBitlen.UserRegion state window windowSize ∧
      GenBitlen.UserRegion state head hashSize ∧
      GenBitlen.UserRegion state previous wsize ∧
      GenBitlen.UserRegion state input inputSize ∧
      GenBitlen.UserRegion state pendingBuf pendingSize ∧
      GenBitlen.UserRegion state output outputSize ∧
      FillWindow.UInt32 (PutByte.cell state (strm + ZStream.availOut)) ∧
      FillWindow.UInt64 (PutByte.cell state (strm + ZStream.totalOut)) ∧
      PutByte.cell state (strm + ZStream.totalOut) +
          BV.norm 32 (PutByte.cell state (strm + ZStream.availOut)) <
        18446744073709551616 ∧
      0 ≤ PutByte.cell state (statePtr + DeflateState.symNext) ∧
      PutByte.cell state (statePtr + DeflateState.symNext) ≤
        PutByte.cell state (statePtr + DeflateState.symEnd) ∧
      DeflateStored.ResumeLayout state statePtr ∧
      FillWindow.Ready state statePtr
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Globals at the `_tr_flush_block` call site after the two local assignments. -/
def flushSelected (state : Globals) (statePtr : Int) : Globals :=
  let buffer := if 0 ≤ PutByte.cell state (statePtr + DeflateState.blockStart) then
    PutByte.cell state (statePtr + DeflateState.window) +
      PutByte.cell state (statePtr + DeflateState.blockStart)
  else 0
  (state.setVar "block_buf" buffer).setVar "stored_len"
    (PutByte.cell state (statePtr + DeflateState.strstart) -
      PutByte.cell state (statePtr + DeflateState.blockStart))

def FlushPublicPost (before after : Globals) (statePtr strm : Int) : Prop :=
  PutByte.cell after (statePtr + DeflateState.strm) =
      PutByte.cell before (statePtr + DeflateState.strm) ∧
    PutByte.cell after (strm + ZStream.state) = statePtr ∧
    FillWindow.StrategyFieldsPreserved before after statePtr strm ∧
    FillWindow.CoreReady after statePtr ∧
    DeflateStored.ResumeLayout after statePtr ∧
    DeflateStored.PendingCursorReady after statePtr ∧
    BV.norm 32 (PutByte.cell after (BiWindup.biValidAddr statePtr)) < 8 ∧
    PutByte.cell after (statePtr + DeflateState.level) =
      PutByte.cell before (statePtr + DeflateState.level) ∧
    PutByte.cell after (statePtr + DeflateState.strategy) =
      PutByte.cell before (statePtr + DeflateState.strategy) ∧
    PutByte.cell after (statePtr + DeflateState.pendingBuf) =
      PutByte.cell before (statePtr + DeflateState.pendingBuf) ∧
    PutByte.cell after (statePtr + DeflateState.pendingBufSize) =
      PutByte.cell before (statePtr + DeflateState.pendingBufSize) ∧
    PutByte.cell after (statePtr + DeflateState.lookahead) =
      PutByte.cell before (statePtr + DeflateState.lookahead) ∧
    PutByte.cell after (statePtr + DeflateState.symEnd) =
      PutByte.cell before (statePtr + DeflateState.symEnd) ∧
    PutByte.cell after (strm + ZStream.totalIn) =
      PutByte.cell before (strm + ZStream.totalIn) ∧
    PutByte.cell after (strm + ZStream.nextIn) =
      PutByte.cell before (strm + ZStream.nextIn) ∧
    PutByte.cell after (strm + ZStream.availIn) =
      PutByte.cell before (strm + ZStream.availIn) ∧
    FillWindow.UInt32 (PutByte.cell after (strm + ZStream.availOut)) ∧
    PutByte.cell before (strm + ZStream.totalOut) ≤
      PutByte.cell after (strm + ZStream.totalOut) ∧
    PutByte.cell after (statePtr + DeflateState.symNext) = 0 ∧
    PutByte.cell after (statePtr + DeflateState.matchesField) = 0 ∧
    (PutByte.cell after (strm + ZStream.availOut) ≠ 0 →
      PutByte.cell after (statePtr + DeflateState.pending) = 0) ∧
    DeflateStored.BufferProgress before after strm

def InRegion (address base length : Int) : Prop :=
  base ≤ address ∧ address < base + length

/-- Complete memory footprint of a Huffman-family strategy.  Besides the
deflate state and stream records, it contains every explicit caller-owned
buffer touched by the strategy and the temporary tree-building workspace. -/
def MayWrite (before : Globals) (statePtr address : Int) : Prop :=
  let strm := PutByte.cell before (statePtr + DeflateState.strm)
  let window := PutByte.cell before (statePtr + DeflateState.window)
  let windowSize := PutByte.cell before (statePtr + DeflateState.windowSize)
  let head := PutByte.cell before (statePtr + DeflateState.head)
  let hashSize := PutByte.cell before (statePtr + DeflateState.hashSize)
  let previous := PutByte.cell before (statePtr + DeflateState.prev)
  let wsize := PutByte.cell before (statePtr + DeflateState.wSize)
  let pendingBuffer := PutByte.cell before (statePtr + DeflateState.pendingBuf)
  let pendingSize := PutByte.cell before (statePtr + DeflateState.pendingBufSize)
  let output := PutByte.cell before (strm + ZStream.nextOut)
  let outputSize := BV.norm 32 (PutByte.cell before (strm + ZStream.availOut))
  let symbolBuffer := PutByte.cell before (statePtr + DeflateState.symBuf)
  let symbolSize := PutByte.cell before (statePtr + DeflateState.symEnd)
  InRegion address statePtr DeflateState.size ∨
    InRegion address strm ZStream.size ∨
    InRegion address window windowSize ∨
    InRegion address head hashSize ∨
    InRegion address previous wsize ∨
    InRegion address pendingBuffer pendingSize ∨
    InRegion address output outputSize ∨
    InRegion address symbolBuffer symbolSize ∨
    InRegion address (statePtr + DeflateState.dynLtree)
      DeflateState.dynLtreeCells ∨
    InRegion address (statePtr + DeflateState.dynDtree)
      DeflateState.dynDtreeCells ∨
    InRegion address (statePtr + DeflateState.blTree)
      DeflateState.blTreeCells ∨
    InRegion address (before.vars "heap_top") 16

/-- Array storage preserved by a flush.  `_tr_flush_block` is called after `block_buf` and `stored_len` have
been selected, and those two caller locals remain changed after the call. -/
structure StorageFrame (before after : Globals) : Prop where
  otherArrays : ∀ name, name ≠ "mem" → after.arrs name = before.arrs name
  memoryLength : (memory after).length = (memory before).length

def UnchangedOutside (before after : Globals) (statePtr : Int) : Prop :=
  StorageFrame before after ∧
    ∀ address, 0 ≤ address → address.toNat < (memory before).length →
      ¬MayWrite before statePtr address →
        PutByte.cell after address = PutByte.cell before address

/-- Frame information exported by the complete `_tr_flush_block` followed by
`flush_pending` sequence at a strategy call site.  The output inequalities say that the new
output slice is a suffix of the old one. -/
structure FlushFramePost (before after : Globals) (statePtr strm : Int) : Prop where
  outside : UnchangedOutside before after statePtr
  outputSlice : FillWindow.OutputSliceReady after statePtr strm
  heapTop : after.vars "heap_top" = before.vars "heap_top"
  streamField : PutByte.cell after (statePtr + DeflateState.strm) =
    PutByte.cell before (statePtr + DeflateState.strm)
  window : PutByte.cell after (statePtr + DeflateState.window) =
    PutByte.cell before (statePtr + DeflateState.window)
  windowSize : PutByte.cell after (statePtr + DeflateState.windowSize) =
    PutByte.cell before (statePtr + DeflateState.windowSize)
  head : PutByte.cell after (statePtr + DeflateState.head) =
    PutByte.cell before (statePtr + DeflateState.head)
  hashSize : PutByte.cell after (statePtr + DeflateState.hashSize) =
    PutByte.cell before (statePtr + DeflateState.hashSize)
  previous : PutByte.cell after (statePtr + DeflateState.prev) =
    PutByte.cell before (statePtr + DeflateState.prev)
  wSize : PutByte.cell after (statePtr + DeflateState.wSize) =
    PutByte.cell before (statePtr + DeflateState.wSize)
  pendingBuffer : PutByte.cell after (statePtr + DeflateState.pendingBuf) =
    PutByte.cell before (statePtr + DeflateState.pendingBuf)
  pendingSize : PutByte.cell after (statePtr + DeflateState.pendingBufSize) =
    PutByte.cell before (statePtr + DeflateState.pendingBufSize)
  symbolBuffer : PutByte.cell after (statePtr + DeflateState.symBuf) =
    PutByte.cell before (statePtr + DeflateState.symBuf)
  symbolSize : PutByte.cell after (statePtr + DeflateState.symEnd) =
    PutByte.cell before (statePtr + DeflateState.symEnd)
  outputLower : PutByte.cell before (strm + ZStream.nextOut) ≤
    PutByte.cell after (strm + ZStream.nextOut)
  outputUpper : PutByte.cell after (strm + ZStream.nextOut) +
      BV.norm 32 (PutByte.cell after (strm + ZStream.availOut)) ≤
    PutByte.cell before (strm + ZStream.nextOut) +
      BV.norm 32 (PutByte.cell before (strm + ZStream.availOut))

/-- Callee readiness at either block-flush site. -/
def FlushSiteReady (state : Globals) (statePtr strm last : Int) : Prop :=
  let selected := flushSelected state statePtr
  let buffer := selected.vars "block_buf"
  let storedLength := selected.vars "stored_len"
  FillWindow.OutputSliceReady state statePtr strm ∧
    TrFlushBlock.Ready selected statePtr buffer storedLength last ∧
    ∀ emitted,
      TrFlushBlock.Plan selected statePtr buffer storedLength last emitted →
        let prepared := PutByte.setCell emitted (statePtr + DeflateState.blockStart)
          (PutByte.cell emitted (statePtr + DeflateState.strstart))
        (FlushPending.Ready prepared strm ∧
          FlushFramePost state (FlushPending.effect prepared strm)
            statePtr strm) ∧
          FlushPublicPost state (FlushPending.effect prepared strm) statePtr strm

def loopSetup (state : Globals) (statePtr : Int) : Globals :=
  (state.setVar "strm" (PutByte.cell state (statePtr + DeflateState.strm))).setVar
    "running" 1

def literalMatched (state : Globals) (statePtr : Int) : Globals :=
  PutByte.setCell state (statePtr + DeflateState.matchLength) 0

def literalTallied (state : Globals) (statePtr : Int) : Globals :=
  let matched := literalMatched state statePtr
  let literal := PutByte.cell matched
    (PutByte.cell matched (statePtr + DeflateState.window) +
      PutByte.cell matched (statePtr + DeflateState.strstart))
  let result := TrTally.effect matched statePtr 0 literal
  result.2.setVar "block_full" result.1

def literalConsumed (state : Globals) (statePtr : Int) : Globals :=
  let tallied := literalTallied state statePtr
  let shortened := PutByte.setCell tallied (statePtr + DeflateState.lookahead)
    (BV.binaryTotal 32 .sub
      (PutByte.cell tallied (statePtr + DeflateState.lookahead)) 1)
  PutByte.setCell shortened (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .add
      (PutByte.cell shortened (statePtr + DeflateState.strstart)) 1)

def FlushTrace (before after : Globals) (statePtr strm last : Int) : Prop :=
  let selected := flushSelected before statePtr
  let buffer := selected.vars "block_buf"
  let storedLength := selected.vars "stored_len"
  ∃ emitted,
    TrFlushBlock.Plan selected statePtr buffer storedLength last emitted ∧
      after = FlushPending.effect
        (PutByte.setCell emitted (statePtr + DeflateState.blockStart)
          (PutByte.cell emitted (statePtr + DeflateState.strstart))) strm

def ConsumeContinues (before after : Globals) (statePtr strm : Int) : Prop :=
  let consumed := literalConsumed before statePtr
  if consumed.vars "block_full" = 0 then after = consumed
  else FlushTrace consumed after statePtr strm 0 ∧
    PutByte.cell after (strm + ZStream.availOut) ≠ 0

inductive LoopStep (statePtr strm flush : Int) : Globals → Globals → Prop where
  | direct {before after}
      (running : before.vars "running" = 1)
      (nonempty : PutByte.cell before (statePtr + DeflateState.lookahead) ≠ 0)
      (consumed : ConsumeContinues before after statePtr strm) :
      LoopStep statePtr strm flush before after
  | afterFill {before filled after}
      (running : before.vars "running" = 1)
      (empty : PutByte.cell before (statePtr + DeflateState.lookahead) = 0)
      (filledPost : FillWindow.Post before filled statePtr)
      (nonempty : PutByte.cell filled (statePtr + DeflateState.lookahead) ≠ 0)
      (consumed : ConsumeContinues filled after statePtr strm) :
      LoopStep statePtr strm flush before after
  | stopped {before filled}
      (running : before.vars "running" = 1)
      (empty : PutByte.cell before (statePtr + DeflateState.lookahead) = 0)
      (filledPost : FillWindow.Post before filled statePtr)
      (stillEmpty : PutByte.cell filled (statePtr + DeflateState.lookahead) = 0)
      (flushes : flush ≠ Constants.Z_NO_FLUSH) :
      LoopStep statePtr strm flush before (filled.setVar "running" 0)

inductive LoopHeadReachable (before : Globals) (statePtr strm flush : Int) :
    Globals → Prop where
  | initial : LoopHeadReachable before statePtr strm flush
      (loopSetup before statePtr)
  | next {current after}
      (reachable : LoopHeadReachable before statePtr strm flush current)
      (step : LoopStep statePtr strm flush current after) :
      LoopHeadReachable before statePtr strm flush after

def ConsumeSitesReady (state : Globals) (statePtr strm : Int) : Prop :=
  let matched := literalMatched state statePtr
  let literal := PutByte.cell matched
    (PutByte.cell matched (statePtr + DeflateState.window) +
      PutByte.cell matched (statePtr + DeflateState.strstart))
  FillWindow.SymbolLayout state statePtr ∧ FillWindow.ActiveLiteralBytes state statePtr ∧
    TrTally.Ready matched statePtr 0 literal ∧
    let consumed := literalConsumed state statePtr
    (if consumed.vars "block_full" = 0 then True
     else FlushSiteReady consumed statePtr strm 0) ∧
      DeflateStored.BufferProgress state consumed strm

def TailSitesReady (state : Globals) (statePtr strm flush : Int) : Prop :=
  let inserted := PutByte.setCell state (statePtr + DeflateState.insert) 0
  FillWindow.CoreReady inserted statePtr ∧
    DeflateStored.ResumeLayout inserted statePtr ∧
    DeflateStored.PendingCursorReady inserted statePtr ∧
    (if flush = Constants.Z_FINISH then FlushSiteReady inserted statePtr strm 1
     else if PutByte.cell inserted (statePtr + DeflateState.symNext) ≠ 0 then
       FlushSiteReady inserted statePtr strm 0
     else True) ∧
      DeflateStored.BufferProgress state inserted strm

def IterationSitesReady (state : Globals)
    (statePtr strm flush : Int) : Prop :=
  FillWindow.CoreReady state statePtr ∧ FillWindow.SymbolLayout state statePtr ∧
    FillWindow.ActiveLiteralBytes state statePtr ∧ FillWindow.StrategyBufferLayout state statePtr ∧
    DeflateStored.ResumeLayout state statePtr ∧
    DeflateStored.PendingCursorReady state statePtr ∧
    if state.vars "running" = 1 then
      if PutByte.cell state (statePtr + DeflateState.lookahead) = 0 then
        FillWindow.Ready state statePtr ∧
          ∀ filled, FillWindow.Post state filled statePtr →
            (if PutByte.cell filled (statePtr + DeflateState.lookahead) = 0 then True
             else ConsumeSitesReady filled statePtr strm) ∧
              DeflateStored.ResumeLayout filled statePtr ∧
              DeflateStored.PendingCursorReady filled statePtr ∧
              DeflateStored.BufferProgress state filled strm
      else ConsumeSitesReady state statePtr strm
    else TailSitesReady state statePtr strm flush

/-- It adds no termination requirement. -/
def HuffSafety (before : Globals) (statePtr flush : Int) : Prop :=
  let strm := PutByte.cell before (statePtr + DeflateState.strm)
  ∀ current, LoopHeadReachable before statePtr strm flush current →
    IterationSitesReady current statePtr strm flush

/-- Canonical function-entry frame used to anchor the safety closure. -/
def entered (state : Globals) (statePtr flush : Int) : Globals :=
  state.setVars
    ["state_ptr", "flush", "strm", "running", "block_full", "block_buf",
      "stored_len"]
    [statePtr, flush, 0, 0, 0, 0, 0]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff
end
