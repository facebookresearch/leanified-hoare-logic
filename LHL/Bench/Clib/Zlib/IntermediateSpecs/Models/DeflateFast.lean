-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateHuff
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FillWindow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InsertString
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LongestMatch
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrTally

/-!
# `deflate_fast`: definitions

The definitions filed under `DeflateFast` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateFast.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateFast
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def MatchBound (state : Globals) (statePtr : Int) : Prop :=
  BV.norm 32 (PutByte.cell state (statePtr + DeflateState.matchLength)) ≤ 258

/-- A fast-strategy emit only requires the delayed insertion cursor to be
empty when enough lookahead exists to insert the current string.  With one or
two trailing bytes, `fill_window` may legitimately leave a nonzero cursor. -/
def PendingInsertReady (state : Globals) (statePtr : Int) : Prop :=
  BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.lookahead)) = true →
    PutByte.cell state (statePtr + DeflateState.insert) = 0

def FlushSiteReady (state : Globals) (statePtr strm last : Int) : Prop :=
  DeflateHuff.FlushSiteReady state statePtr strm last ∧
    MatchBound state statePtr ∧
    ∀ after, DeflateHuff.FlushTrace state after statePtr strm last →
      MatchBound after statePtr

def insertCurrentEffect (state : Globals) (statePtr : Int) : Int × Globals :=
  let reset := state.setVar "hash_head" 0
  if BV.relation 32 .ule 3
      (PutByte.cell reset (statePtr + DeflateState.lookahead)) then
    let outcome := InsertString.effect reset statePtr
      (PutByte.cell reset (statePtr + DeflateState.strstart))
    (outcome.1, outcome.2.setVar "hash_head" outcome.1)
  else (0, reset)

def matchGuard (state : Globals) (statePtr : Int) : Bool :=
  decide (state.vars "hash_head" ≠ 0) &&
    BV.relation 32 .ule
      (BV.binaryTotal 32 .sub
        (PutByte.cell state (statePtr + DeflateState.strstart))
        (state.vars "hash_head"))
      (BV.binaryTotal 32 .sub
        (PutByte.cell state (statePtr + DeflateState.wSize)) 262)

def findCurrentEffect (state : Globals) (statePtr : Int) : Globals :=
  let inserted := (insertCurrentEffect state statePtr).2
  if matchGuard inserted statePtr then
    let outcome := LongestMatch.effect inserted statePtr
      (inserted.vars "hash_head")
    PutByte.setCell (outcome.2.setVar "match_len" outcome.1)
      (statePtr + DeflateState.matchLength) outcome.1
  else inserted

def FindCurrentReady (state : Globals) (statePtr : Int) : Prop :=
  let reset := state.setVar "hash_head" 0
  (if BV.relation 32 .ule 3
      (PutByte.cell reset (statePtr + DeflateState.lookahead)) then
    InsertString.Ready reset statePtr
      (PutByte.cell reset (statePtr + DeflateState.strstart))
  else True) ∧
    let inserted := (insertCurrentEffect state statePtr).2
    if matchGuard inserted statePtr then
      LongestMatch.Ready inserted statePtr (inserted.vars "hash_head")
    else True

def matchTallied (state : Globals) (statePtr : Int) : Globals :=
  let distance := BV.binaryTotal 32 .sub
    (PutByte.cell state (statePtr + DeflateState.strstart))
    (PutByte.cell state (statePtr + DeflateState.matchStart))
  let length := BV.binaryTotal 32 .sub
    (PutByte.cell state (statePtr + DeflateState.matchLength)) 3
  let outcome := TrTally.effect state statePtr distance length
  outcome.2.setVar "block_full" outcome.1

def afterMatchTally (state : Globals) (statePtr : Int) : Globals :=
  let tallied := matchTallied state statePtr
  PutByte.setCell tallied (statePtr + DeflateState.lookahead)
    (BV.binaryTotal 32 .sub
      (PutByte.cell tallied (statePtr + DeflateState.lookahead))
      (PutByte.cell tallied (statePtr + DeflateState.matchLength)))

def acceptedSetup (state : Globals) (statePtr : Int) : Globals :=
  let remaining := PutByte.setCell state (statePtr + DeflateState.matchLength)
    (BV.binaryTotal 32 .sub
      (PutByte.cell state (statePtr + DeflateState.matchLength)) 1)
  remaining.setVar "inserting" 1

def acceptedStep (state : Globals) (statePtr : Int) : Globals :=
  let advanced := PutByte.setCell state (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .add
      (PutByte.cell state (statePtr + DeflateState.strstart)) 1)
  let outcome := InsertString.effect advanced statePtr
    (PutByte.cell advanced (statePtr + DeflateState.strstart))
  let inserted := outcome.2.setVar "hash_head" outcome.1
  let remaining := PutByte.setCell inserted (statePtr + DeflateState.matchLength)
    (BV.binaryTotal 32 .sub
      (PutByte.cell inserted (statePtr + DeflateState.matchLength)) 1)
  if PutByte.cell remaining (statePtr + DeflateState.matchLength) = 0 then
    remaining.setVar "inserting" 0
  else remaining

inductive InsertAcceptedReachable
    (start : Globals) (statePtr : Int) : Globals → Prop where
  | initial : InsertAcceptedReachable start statePtr start
  | next {current}
      (reachable : InsertAcceptedReachable start statePtr current)
      (running : current.vars "inserting" = 1) :
      InsertAcceptedReachable start statePtr (acceptedStep current statePtr)

def acceptedFinish (state : Globals) (statePtr : Int) : Globals :=
  PutByte.setCell state (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .add
      (PutByte.cell state (statePtr + DeflateState.strstart)) 1)

def InsertAcceptedPost (before : Globals) (statePtr : Int) (after : Globals) : Prop :=
  ∃ stopped,
    InsertAcceptedReachable (acceptedSetup (afterMatchTally before statePtr) statePtr)
        statePtr stopped ∧
      stopped.vars "inserting" ≠ 1 ∧
      after = acceptedFinish stopped statePtr

def InsertAcceptedReady (state : Globals) (statePtr : Int) : Prop :=
  ∀ current, InsertAcceptedReachable state statePtr current →
    if current.vars "inserting" = 1 then
      let advanced := PutByte.setCell current (statePtr + DeflateState.strstart)
        (BV.binaryTotal 32 .add
          (PutByte.cell current (statePtr + DeflateState.strstart)) 1)
      InsertString.Ready advanced statePtr
        (PutByte.cell advanced (statePtr + DeflateState.strstart))
    else True

def skipAcceptedEffect (state : Globals) (statePtr : Int) : Globals :=
  let advanced := PutByte.setCell state (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .add
      (PutByte.cell state (statePtr + DeflateState.strstart))
      (PutByte.cell state (statePtr + DeflateState.matchLength)))
  let reset := PutByte.setCell advanced (statePtr + DeflateState.matchLength) 0
  let firstAddress := PutByte.cell reset (statePtr + DeflateState.window) +
    PutByte.cell reset (statePtr + DeflateState.strstart)
  let first := PutByte.setCell reset (statePtr + DeflateState.insH)
    (BV.norm 8 (PutByte.cell reset firstAddress))
  let secondAddress := PutByte.cell first (statePtr + DeflateState.window) +
    PutByte.cell first (statePtr + DeflateState.strstart) + 1
  let mixed := BV.binaryTotal 32 .xor
    (BV.binaryTotal 32 .shl
      (PutByte.cell first (statePtr + DeflateState.insH))
      (PutByte.cell first (statePtr + DeflateState.hashShift)))
    (BV.norm 8 (PutByte.cell first secondAddress))
  PutByte.setCell first (statePtr + DeflateState.insH)
    (BV.binaryTotal 32 .and mixed
      (PutByte.cell first (statePtr + DeflateState.hashMask)))

def SkipAcceptedReady (state : Globals) (statePtr : Int) : Prop :=
  let advanced := PutByte.setCell state (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .add
      (PutByte.cell state (statePtr + DeflateState.strstart))
      (PutByte.cell state (statePtr + DeflateState.matchLength)))
  let reset := PutByte.setCell advanced (statePtr + DeflateState.matchLength) 0
  let firstAddress := PutByte.cell reset (statePtr + DeflateState.window) +
    PutByte.cell reset (statePtr + DeflateState.strstart)
  PutByte.ValidRead reset firstAddress 1 ∧
    let first := PutByte.setCell reset (statePtr + DeflateState.insH)
      (BV.norm 8 (PutByte.cell reset firstAddress))
    let secondAddress := PutByte.cell first (statePtr + DeflateState.window) +
      PutByte.cell first (statePtr + DeflateState.strstart) + 1
    PutByte.ValidRead first secondAddress 1

def literalEffect (state : Globals) (statePtr : Int) : Globals :=
  let address := PutByte.cell state (statePtr + DeflateState.window) +
    PutByte.cell state (statePtr + DeflateState.strstart)
  let outcome := TrTally.effect state statePtr 0 (PutByte.cell state address)
  let tallied := outcome.2.setVar "block_full" outcome.1
  let shortened := PutByte.setCell tallied (statePtr + DeflateState.lookahead)
    (BV.binaryTotal 32 .sub
      (PutByte.cell tallied (statePtr + DeflateState.lookahead)) 1)
  PutByte.setCell shortened (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .add
      (PutByte.cell shortened (statePtr + DeflateState.strstart)) 1)

def MatchSitesReady (state : Globals) (statePtr : Int) : Prop :=
  let distance := BV.binaryTotal 32 .sub
    (PutByte.cell state (statePtr + DeflateState.strstart))
    (PutByte.cell state (statePtr + DeflateState.matchStart))
  let length := BV.binaryTotal 32 .sub
    (PutByte.cell state (statePtr + DeflateState.matchLength)) 3
  TrTally.Ready state statePtr distance length ∧
    let shortened := afterMatchTally state statePtr
    if BV.relation 32 .ule
          (PutByte.cell shortened (statePtr + DeflateState.matchLength))
          (PutByte.cell shortened (statePtr + DeflateState.maxLazyMatch)) &&
        BV.relation 32 .ule 3
          (PutByte.cell shortened (statePtr + DeflateState.lookahead)) then
      InsertAcceptedReady (acceptedSetup shortened statePtr) statePtr
    else SkipAcceptedReady shortened statePtr

def LiteralSitesReady (state : Globals) (statePtr : Int) : Prop :=
  let address := PutByte.cell state (statePtr + DeflateState.window) +
    PutByte.cell state (statePtr + DeflateState.strstart)
  PutByte.ValidRead state address 1 ∧
    TrTally.Ready state statePtr 0 (PutByte.cell state address)

inductive EmitPost (before : Globals) (statePtr : Int) : Globals → Prop where
  | matchedInserted {after}
      (isMatch : BV.relation 32 .ule 3
        (PutByte.cell before (statePtr + DeflateState.matchLength)) = true)
      (inserts : (BV.relation 32 .ule
          (PutByte.cell (afterMatchTally before statePtr)
            (statePtr + DeflateState.matchLength))
          (PutByte.cell (afterMatchTally before statePtr)
            (statePtr + DeflateState.maxLazyMatch)) &&
        BV.relation 32 .ule 3
          (PutByte.cell (afterMatchTally before statePtr)
            (statePtr + DeflateState.lookahead))) = true)
      (post : InsertAcceptedPost before statePtr after) :
      EmitPost before statePtr after
  | matchedSkipped
      (isMatch : BV.relation 32 .ule 3
        (PutByte.cell before (statePtr + DeflateState.matchLength)) = true)
      (skips : (BV.relation 32 .ule
          (PutByte.cell (afterMatchTally before statePtr)
            (statePtr + DeflateState.matchLength))
          (PutByte.cell (afterMatchTally before statePtr)
            (statePtr + DeflateState.maxLazyMatch)) &&
        BV.relation 32 .ule 3
          (PutByte.cell (afterMatchTally before statePtr)
            (statePtr + DeflateState.lookahead))) = false) :
      EmitPost before statePtr
        (skipAcceptedEffect (afterMatchTally before statePtr) statePtr)
  | literal
      (notMatch : BV.relation 32 .ule 3
        (PutByte.cell before (statePtr + DeflateState.matchLength)) = false) :
      EmitPost before statePtr (literalEffect before statePtr)

/-- A selected match must fit the two-byte distance representation written by
`_tr_tally`.  This predicate is stated on the state after `findCurrentEffect`,
where `matchLength` and `matchStart` are the values actually consumed by the
emitter. -/
def MatchDistanceBound (state : Globals) (statePtr : Int) : Prop :=
  BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.matchLength)) = true →
    let distance := BV.binaryTotal 32 .sub
      (PutByte.cell state (statePtr + DeflateState.strstart))
      (PutByte.cell state (statePtr + DeflateState.matchStart))
    1 ≤ distance ∧ distance < 65536

def EmitSitesReady (state : Globals) (statePtr strm : Int) : Prop :=
  MatchBound state statePtr ∧
    (if BV.relation 32 .ule 3
        (PutByte.cell state (statePtr + DeflateState.matchLength)) then
      MatchSitesReady state statePtr
    else LiteralSitesReady state statePtr) ∧
    (∀ emitted, EmitPost state statePtr emitted →
      (if emitted.vars "block_full" = 0 then True
       else FlushSiteReady emitted statePtr strm 0) ∧
        DeflateStored.BufferProgress state emitted strm) ∧
    MatchDistanceBound state statePtr ∧
    PendingInsertReady state statePtr

inductive EmitContinues (before : Globals) (statePtr strm : Int) : Globals → Prop where
  | direct {emitted}
      (post : EmitPost before statePtr emitted)
      (notFull : emitted.vars "block_full" = 0) :
      EmitContinues before statePtr strm emitted
  | flushed {emitted final}
      (post : EmitPost before statePtr emitted)
      (full : emitted.vars "block_full" ≠ 0)
      (trace : DeflateHuff.FlushTrace emitted final statePtr strm 0)
      (outputNonempty : PutByte.cell final (strm + ZStream.availOut) ≠ 0) :
      EmitContinues before statePtr strm final

def FindEmitSitesReady (state : Globals) (statePtr strm : Int) : Prop :=
  FillWindow.ActiveLiteralBytes state statePtr ∧
    FindCurrentReady state statePtr ∧
    EmitSitesReady (findCurrentEffect state statePtr) statePtr strm ∧
    DeflateStored.BufferProgress state (findCurrentEffect state statePtr) strm

inductive LoopStep (statePtr strm flush : Int) : Globals → Globals → Prop where
  | direct {before after}
      (running : before.vars "running" = 1)
      (large : BV.relation 32 .ult
        (PutByte.cell before (statePtr + DeflateState.lookahead)) 262 = false)
      (continued : EmitContinues
        (findCurrentEffect before statePtr) statePtr strm after) :
      LoopStep statePtr strm flush before after
  | afterFill {before filled after}
      (running : before.vars "running" = 1)
      (small : BV.relation 32 .ult
        (PutByte.cell before (statePtr + DeflateState.lookahead)) 262 = true)
      (filledPost : FillWindow.Post before filled statePtr)
      (notEarly : ¬ (BV.relation 32 .ult
          (PutByte.cell filled (statePtr + DeflateState.lookahead)) 262 = true ∧
        flush = Constants.Z_NO_FLUSH))
      (nonempty : PutByte.cell filled (statePtr + DeflateState.lookahead) ≠ 0)
      (continued : EmitContinues
        (findCurrentEffect filled statePtr) statePtr strm after) :
      LoopStep statePtr strm flush before after
  | stopped {before filled}
      (running : before.vars "running" = 1)
      (small : BV.relation 32 .ult
        (PutByte.cell before (statePtr + DeflateState.lookahead)) 262 = true)
      (filledPost : FillWindow.Post before filled statePtr)
      (notEarly : ¬ (BV.relation 32 .ult
          (PutByte.cell filled (statePtr + DeflateState.lookahead)) 262 = true ∧
        flush = Constants.Z_NO_FLUSH))
      (empty : PutByte.cell filled (statePtr + DeflateState.lookahead) = 0) :
      LoopStep statePtr strm flush before (filled.setVar "running" 0)

inductive LoopHeadReachable (before : Globals) (statePtr strm flush : Int) :
    Globals → Prop where
  | initial : LoopHeadReachable before statePtr strm flush
      (DeflateHuff.loopSetup before statePtr)
  | next {current after}
      (reachable : LoopHeadReachable before statePtr strm flush current)
      (step : LoopStep statePtr strm flush current after) :
      LoopHeadReachable before statePtr strm flush after

def tailInserted (state : Globals) (statePtr : Int) : Globals :=
  if PutByte.cell state (statePtr + DeflateState.strstart) < 2 then
    PutByte.setCell state (statePtr + DeflateState.insert)
      (PutByte.cell state (statePtr + DeflateState.strstart))
  else PutByte.setCell state (statePtr + DeflateState.insert) 2

def TailSitesReady (state : Globals) (statePtr strm flush : Int) : Prop :=
  let inserted := tailInserted state statePtr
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
    FillWindow.SymbolLayout state statePtr ∧
    FillWindow.ActiveLiteralBytes state statePtr ∧
    FillWindow.StrategyBufferLayout state statePtr ∧
    MatchBound state statePtr ∧
    DeflateStored.ResumeLayout state statePtr ∧
    DeflateStored.PendingCursorReady state statePtr ∧
    if state.vars "running" = 1 then
      if BV.relation 32 .ult
          (PutByte.cell state (statePtr + DeflateState.lookahead)) 262 then
        FillWindow.Ready state statePtr ∧
          ∀ filled, FillWindow.Post state filled statePtr →
            (if BV.relation 32 .ult
                  (PutByte.cell filled (statePtr + DeflateState.lookahead)) 262 = true ∧
                  flush = Constants.Z_NO_FLUSH then
                MatchBound filled statePtr
              else if PutByte.cell filled (statePtr + DeflateState.lookahead) = 0 then True
              else FindEmitSitesReady filled statePtr strm) ∧
              DeflateStored.ResumeLayout filled statePtr ∧
              DeflateStored.PendingCursorReady filled statePtr ∧
              DeflateStored.BufferProgress state filled strm
      else FindEmitSitesReady state statePtr strm
    else TailSitesReady state statePtr strm flush

def FastSafety (before : Globals) (statePtr flush : Int) : Prop :=
  let strm := PutByte.cell before (statePtr + DeflateState.strm)
  ∀ current, LoopHeadReachable before statePtr strm flush current →
    IterationSitesReady current statePtr strm flush

def UnchangedOutside (before after : Globals) (statePtr : Int) : Prop :=
  DeflateHuff.UnchangedOutside before after statePtr

def entered (state : Globals) (statePtr flush : Int) : Globals :=
  state.setVars
    ["state_ptr", "flush", "strm", "running", "hash_head", "match_len",
      "block_full", "inserting", "block_buf", "stored_len"]
    [statePtr, flush, 0, 0, 0, 0, 0, 0, 0, 0]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateFast
end
