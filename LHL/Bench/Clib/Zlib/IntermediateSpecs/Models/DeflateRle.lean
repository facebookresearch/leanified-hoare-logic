-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateHuff
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FillWindow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrTally

/-!
# `deflate_rle`: definitions

The definitions filed under `DeflateRle` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateRle.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateRle
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Public bound advertised by the RLE strategy. -/
def MatchBound (state : Globals) (statePtr : Int) : Prop :=
  BV.norm 32 (PutByte.cell state (statePtr + DeflateState.matchLength)) ≤ 258

def findRunActive (state : Globals) (statePtr : Int) : Bool :=
  BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.lookahead)) &&
    decide (0 < PutByte.cell state (statePtr + DeflateState.strstart))

def findRunReset (state : Globals) (statePtr : Int) : Globals :=
  PutByte.setCell state (statePtr + DeflateState.matchLength) 0

/-- Globals immediately before the three-byte prefix test. -/
def scanPrepared (state : Globals) (statePtr : Int) : Globals :=
  let scan := PutByte.cell state (statePtr + DeflateState.window) +
    PutByte.cell state (statePtr + DeflateState.strstart) - 1
  let atScan := state.setVar "scan" scan
  let withPrevious := atScan.setVar "previous" (BV.norm 8 (PutByte.cell atScan scan))
  withPrevious.setVar "scan" (scan + 1)

def prefixMatches (state : Globals) : Bool :=
  BV.relation 8 .eq (state.vars "previous")
      (PutByte.cell state (state.vars "scan")) &&
    BV.relation 8 .eq (state.vars "previous")
      (PutByte.cell state (state.vars "scan" + 1)) &&
    BV.relation 8 .eq (state.vars "previous")
      (PutByte.cell state (state.vars "scan" + 2))

def scanStarted (state : Globals) (statePtr : Int) : Globals :=
  let withEnd := state.setVar "strend"
    (PutByte.cell state (statePtr + DeflateState.window) +
      PutByte.cell state (statePtr + DeflateState.strstart) + 258)
  let withScan := withEnd.setVar "scan" (withEnd.vars "scan" + 2)
  withScan.setVar "scanning" 1

def scanStep (state : Globals) : Globals :=
  let advanced := state.setVar "scan" (state.vars "scan" + 1)
  if BV.relation 8 .eq (advanced.vars "previous")
      (PutByte.cell advanced (advanced.vars "scan")) then
    advanced
  else advanced.setVar "scanning" 0

inductive ScanReachable (start : Globals) : Globals → Prop where
  | initial : ScanReachable start start
  | next {current}
      (reachable : ScanReachable start current)
      (scanning : current.vars "scanning" = 1)
      (beforeEnd : current.vars "scan" < current.vars "strend") :
      ScanReachable start (scanStep current)

def findRunFinished (state : Globals) (statePtr : Int) : Globals :=
  let measured := PutByte.setCell state (statePtr + DeflateState.matchLength)
    (BV.binaryTotal 32 .sub 258
      (state.vars "strend" - state.vars "scan"))
  if BV.relation 32 .ult
      (PutByte.cell measured (statePtr + DeflateState.lookahead))
      (PutByte.cell measured (statePtr + DeflateState.matchLength)) then
    PutByte.setCell measured (statePtr + DeflateState.matchLength)
      (PutByte.cell measured (statePtr + DeflateState.lookahead))
  else measured

/-- Exact terminating traces of the internal `findRun` command. -/
inductive FindRunPost (before : Globals) (statePtr : Int) : Globals → Prop where
  | inactive
      (condition : findRunActive before statePtr = false) :
      FindRunPost before statePtr (findRunReset before statePtr)
  | prefixMiss
      (condition : findRunActive before statePtr = true)
      (mismatch : prefixMatches
        (scanPrepared (findRunReset before statePtr) statePtr) = false) :
      FindRunPost before statePtr
        (scanPrepared (findRunReset before statePtr) statePtr)
  | prefixHit {final}
      (condition : findRunActive before statePtr = true)
      (matched : prefixMatches
        (scanPrepared (findRunReset before statePtr) statePtr) = true)
      (reachable : ScanReachable
        (scanStarted (scanPrepared (findRunReset before statePtr) statePtr)
          statePtr) final)
      (stopped : final.vars "scanning" ≠ 1 ∨
        final.vars "strend" ≤ final.vars "scan") :
      FindRunPost before statePtr (findRunFinished final statePtr)

/-- `findRun` can read exactly the previous byte through byte 258. -/
def FindRunReady (state : Globals) (statePtr : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧
    if findRunActive state statePtr then
      let reset := findRunReset state statePtr
      RegionValid reset
        (PutByte.cell reset (statePtr + DeflateState.window) +
          PutByte.cell reset (statePtr + DeflateState.strstart) - 1) 260
    else True

def emitMatch (state : Globals) (statePtr : Int) : Globals :=
  let result := TrTally.effect state statePtr 1
    (BV.binaryTotal 32 .sub
      (PutByte.cell state (statePtr + DeflateState.matchLength)) 3)
  let tallied := result.2.setVar "block_full" result.1
  let shortened := PutByte.setCell tallied (statePtr + DeflateState.lookahead)
    (BV.binaryTotal 32 .sub
      (PutByte.cell tallied (statePtr + DeflateState.lookahead))
      (PutByte.cell tallied (statePtr + DeflateState.matchLength)))
  let advanced := PutByte.setCell shortened (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .add
      (PutByte.cell shortened (statePtr + DeflateState.strstart))
      (PutByte.cell shortened (statePtr + DeflateState.matchLength)))
  PutByte.setCell advanced (statePtr + DeflateState.matchLength) 0

def emitLiteral (state : Globals) (statePtr : Int) : Globals :=
  let literal := PutByte.cell state
    (PutByte.cell state (statePtr + DeflateState.window) +
      PutByte.cell state (statePtr + DeflateState.strstart))
  let result := TrTally.effect state statePtr 0 literal
  let tallied := result.2.setVar "block_full" result.1
  let shortened := PutByte.setCell tallied (statePtr + DeflateState.lookahead)
    (BV.binaryTotal 32 .sub
      (PutByte.cell tallied (statePtr + DeflateState.lookahead)) 1)
  PutByte.setCell shortened (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .add
      (PutByte.cell shortened (statePtr + DeflateState.strstart)) 1)

def emitEffect (state : Globals) (statePtr : Int) : Globals :=
  if BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.matchLength)) then
    emitMatch state statePtr
  else emitLiteral state statePtr

/-- Huff's flush readiness plus preservation of RLE's public match bound. -/
def FlushSiteReady (state : Globals) (statePtr strm last : Int) : Prop :=
  LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.FlushSiteReady
      state statePtr strm last ∧
    MatchBound state statePtr ∧
    ∀ after,
      LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.FlushTrace
          state after statePtr strm last →
        MatchBound after statePtr

def EmitSitesReady (state : Globals) (statePtr strm : Int) : Prop :=
  MatchBound state statePtr ∧
    (if BV.relation 32 .ule 3
        (PutByte.cell state (statePtr + DeflateState.matchLength)) then
      TrTally.Ready state statePtr 1
        (BV.binaryTotal 32 .sub
          (PutByte.cell state (statePtr + DeflateState.matchLength)) 3)
    else
      let address := PutByte.cell state (statePtr + DeflateState.window) +
        PutByte.cell state (statePtr + DeflateState.strstart)
      PutByte.ValidRead state address 1 ∧
        TrTally.Ready state statePtr 0 (PutByte.cell state address)) ∧
    let emitted := emitEffect state statePtr
    (if emitted.vars "block_full" = 0 then True
     else FlushSiteReady emitted statePtr strm 0) ∧
      DeflateStored.BufferProgress state emitted strm

def FindEmitSitesReady (state : Globals) (statePtr strm : Int) : Prop :=
  FindRunReady state statePtr ∧
    LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow.ActiveLiteralBytes
      state statePtr ∧
    ∀ found, FindRunPost state statePtr found →
      EmitSitesReady found statePtr strm ∧
        DeflateStored.BufferProgress state found strm

def EmitContinues (before after : Globals) (statePtr strm : Int) : Prop :=
  let emitted := emitEffect before statePtr
  if emitted.vars "block_full" = 0 then after = emitted
  else
    LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.FlushTrace
        emitted after statePtr strm 0 ∧
      PutByte.cell after (strm + ZStream.availOut) ≠ 0

inductive LoopStep (statePtr strm flush : Int) : Globals → Globals → Prop where
  | direct {before found after}
      (running : before.vars "running" = 1)
      (large : BV.relation 32 .ule
        (PutByte.cell before (statePtr + DeflateState.lookahead)) 258 = false)
      (foundPost : FindRunPost before statePtr found)
      (emitted : EmitContinues found after statePtr strm) :
      LoopStep statePtr strm flush before after
  | afterFill {before filled found after}
      (running : before.vars "running" = 1)
      (small : BV.relation 32 .ule
        (PutByte.cell before (statePtr + DeflateState.lookahead)) 258 = true)
      (filledPost : FillWindow.Post before filled statePtr)
      (notEarly : ¬ (BV.relation 32 .ule
          (PutByte.cell filled (statePtr + DeflateState.lookahead)) 258 = true ∧
        flush = Constants.Z_NO_FLUSH))
      (nonempty : PutByte.cell filled (statePtr + DeflateState.lookahead) ≠ 0)
      (foundPost : FindRunPost filled statePtr found)
      (emitted : EmitContinues found after statePtr strm) :
      LoopStep statePtr strm flush before after
  | stopped {before filled}
      (running : before.vars "running" = 1)
      (small : BV.relation 32 .ule
        (PutByte.cell before (statePtr + DeflateState.lookahead)) 258 = true)
      (filledPost : FillWindow.Post before filled statePtr)
      (notEarly : ¬ (BV.relation 32 .ule
          (PutByte.cell filled (statePtr + DeflateState.lookahead)) 258 = true ∧
        flush = Constants.Z_NO_FLUSH))
      (empty : PutByte.cell filled (statePtr + DeflateState.lookahead) = 0) :
      LoopStep statePtr strm flush before (filled.setVar "running" 0)

inductive LoopHeadReachable (before : Globals) (statePtr strm flush : Int) :
    Globals → Prop where
  | initial : LoopHeadReachable before statePtr strm flush
      (LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.loopSetup before statePtr)
  | next {current after}
      (reachable : LoopHeadReachable before statePtr strm flush current)
      (step : LoopStep statePtr strm flush current after) :
      LoopHeadReachable before statePtr strm flush after

def TailSitesReady (state : Globals) (statePtr strm flush : Int) : Prop :=
  let inserted := PutByte.setCell state (statePtr + DeflateState.insert) 0
  FillWindow.CoreReady inserted statePtr ∧
    DeflateStored.ResumeLayout inserted statePtr ∧
    DeflateStored.PendingCursorReady inserted statePtr ∧
    (if flush = Constants.Z_FINISH then FlushSiteReady inserted statePtr strm 1
   else if PutByte.cell inserted (statePtr + DeflateState.symNext) ≠ 0 then
     FlushSiteReady inserted statePtr strm 0
     else MatchBound inserted statePtr) ∧
      DeflateStored.BufferProgress state inserted strm

def IterationSitesReady (state : Globals)
    (statePtr strm flush : Int) : Prop :=
  FillWindow.CoreReady state statePtr ∧
    LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow.SymbolLayout state statePtr ∧
    LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow.ActiveLiteralBytes
      state statePtr ∧
    LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow.StrategyBufferLayout
      state statePtr ∧
    DeflateStored.ResumeLayout state statePtr ∧
    DeflateStored.PendingCursorReady state statePtr ∧
    if state.vars "running" = 1 then
      if BV.relation 32 .ule
          (PutByte.cell state (statePtr + DeflateState.lookahead)) 258 then
        FillWindow.Ready state statePtr ∧
          ∀ filled, FillWindow.Post state filled statePtr →
            (if BV.relation 32 .ule
                (PutByte.cell filled (statePtr + DeflateState.lookahead)) 258 = true ∧
                flush = Constants.Z_NO_FLUSH then
              MatchBound filled statePtr
            else if PutByte.cell filled (statePtr + DeflateState.lookahead) = 0 then
              True
            else FindEmitSitesReady filled statePtr strm) ∧
              DeflateStored.ResumeLayout filled statePtr ∧
              DeflateStored.PendingCursorReady filled statePtr ∧
              DeflateStored.BufferProgress state filled strm
      else FindEmitSitesReady state statePtr strm
    else TailSitesReady state statePtr strm flush

def RleSafety (before : Globals) (statePtr flush : Int) : Prop :=
  let strm := PutByte.cell before (statePtr + DeflateState.strm)
  ∀ current, LoopHeadReachable before statePtr strm flush current →
    IterationSitesReady current statePtr strm flush

def UnchangedOutside (before after : Globals) (statePtr : Int) : Prop :=
  LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.UnchangedOutside
    before after statePtr

def entered (state : Globals) (statePtr flush : Int) : Globals :=
  state.setVars
    ["state_ptr", "flush", "strm", "running", "block_full", "block_buf",
      "stored_len", "scan", "previous", "strend", "scanning"]
    [statePtr, flush, 0, 0, 0, 0, 0, 0, 0, 0, 0]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateRle
end
