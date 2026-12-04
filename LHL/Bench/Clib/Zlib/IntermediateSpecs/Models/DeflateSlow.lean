-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.CompressDynamicBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateFast
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateHuff
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateRle
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.FillWindow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Inflate
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InsertString
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LongestMatch
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrTally
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Tokens

/-!
# `deflate_slow`: definitions

The definitions filed under `DeflateSlow` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateSlow.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Structural state that survives a public call and is sufficient, once the
caller installs fresh input/output slices, to rebuild a strategy precondition. -/
def ResumeStructural (state : Globals) (statePtr : Int) : Prop :=
  FillWindow.CoreReady state statePtr ∧ DeflateStored.ResumeLayout state statePtr ∧
    DeflateStored.PendingCursorReady state statePtr ∧
    0 ≤ PutByte.cell state (statePtr + DeflateState.symNext) ∧
    PutByte.cell state (statePtr + DeflateState.symNext) ≤
      PutByte.cell state (statePtr + DeflateState.symEnd) ∧
    DeflateStateCheck.result state
      (PutByte.cell state (statePtr + DeflateState.strm)) = 0

/-- The live prefix of the bit accumulator is represented canonically: bits
above `bi_valid` are zero.  Quiescence bounds the number of live bits, while this
predicate records their physical representation. -/
def PendingBitBufferCanonical (state : Globals) (statePtr : Int) : Prop :=
  (BV.norm 16 (PutByte.cell state (BiWindup.biBufAddr statePtr))).toNat <
    2 ^ (BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr))).toNat

/-- Public aliases for the common strategy-level buffer relation. -/
abbrev BufferView := DeflateStored.BufferView

/-- Conservative count of 16383-byte fallback blocks, with one additional
block reserved for the terminal boundary (including an empty final block). -/
def roundTripBlockCount (sourceLength : Int) : Int :=
  sourceLength / 16383 + 1

/-- One byte of already-produced output may still live only in the bit
buffer.  `bi_windup` merely moves this unit into `pending`. -/
def roundTripBufferedByteCredit (state : Globals) (statePtr : Int) : Int :=
  if BV.norm 32 (PutByte.cell state (statePtr + DeflateState.biValid)) = 0 then 0 else 1

/-- Inductive Window-15 history at a `compress2` call boundary.  The first
call has not emitted the wrapper header yet; every resumed call has already
committed its canonical first byte to the cumulative output prefix. -/
def RoundTripWindow15Ready (state : Globals) (strm : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  (PutByte.cell state (statePtr + DeflateState.status) = DeflateState.INIT_STATE ∧
      PutByte.cell state (statePtr + DeflateState.wrap) = 1 ∧
      PutByte.cell state (statePtr + DeflateState.wBits) = 15 ∧
      PutByte.cell state (statePtr + DeflateState.strstart) = 0 ∧
      PutByte.cell state (strm + ZStream.totalOut) = 0) ∨
    (PutByte.cell state (statePtr + DeflateState.status) ≠ DeflateState.INIT_STATE ∧
      IntermediateSpecs.Inflate.Window15Encoded
        (region state (outputBase state strm)
          (PutByte.cell state (strm + ZStream.totalOut))))

/-- The whole output allocation belongs to the caller and lies strictly
before the stream structure.  -/
structure RoundTripOutputLayout (state : Globals) (strm : Int) : Prop where
  totalOutNonnegative : 0 ≤ PutByte.cell state (strm + ZStream.totalOut)
  availOutNonnegative : 0 ≤ PutByte.cell state (strm + ZStream.availOut)
  leftNonnegative : 0 ≤ state.vars "left"
  allocationValid : RegionValid state (outputBase state strm)
    (PutByte.cell state (strm + ZStream.totalOut) +
      PutByte.cell state (strm + ZStream.availOut) + state.vars "left")
  allocationBeforeStream : outputBase state strm +
      (PutByte.cell state (strm + ZStream.totalOut) +
        PutByte.cell state (strm + ZStream.availOut) + state.vars "left") ≤ strm

/-- The concrete compressor wrapper always initializes the backend at zlib's
default level and with the default strategy.  Keeping this fact in the
specialized round-trip contract makes the selected backend deterministic
without strengthening the canonical public `deflate` contract. -/
def RoundTripDefaultConfig (state : Globals) (statePtr : Int) : Prop :=
  PutByte.cell state (statePtr + DeflateState.level) = 6 ∧
    PutByte.cell state (statePtr + DeflateState.strategy) =
      Constants.Z_DEFAULT_STRATEGY
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Such a direct entry must have no delayed hash insertion. -/
def DirectInsertReady (state : Globals) (statePtr : Int) : Prop :=
  BV.relation 32 .ult
      (PutByte.cell state (statePtr + DeflateState.lookahead)) 262 = false →
    PutByte.cell state (statePtr + DeflateState.insert) = 0

/-- If `findCurrentEffect` does not call `longest_match`, `matchLength` is
left unchanged; when it does, `longest_match` seeds its search from
`prevLength`.  Both fallback values must therefore stay below `MIN_MATCH`. -/
def FallbackMatchReady (state : Globals) (statePtr : Int) : Prop :=
  BV.norm 32 (PutByte.cell state (statePtr + DeflateState.matchLength)) ≤ 2 ∧
    BV.norm 32 (PutByte.cell state (statePtr + DeflateState.prevLength)) ≤ 2
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def PrevLengthBound (state : Globals) (statePtr : Int) : Prop :=
  BV.norm 32 (PutByte.cell state (statePtr + DeflateState.prevLength)) ≤ 258

def LazyBounds (state : Globals) (statePtr : Int) : Prop :=
  LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateRle.MatchBound state statePtr ∧
    PrevLengthBound state statePtr

def previousGuard (state : Globals) (statePtr : Int) : Bool :=
  BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.prevLength)) &&
    BV.relation 32 .ule
      (PutByte.cell state (statePtr + DeflateState.matchLength))
      (PutByte.cell state (statePtr + DeflateState.prevLength))

/-- If the lazy parser will emit the previous match, its unsigned length
subtraction fits in the currently available lookahead. -/
def PreviousMatchRoom (state : Globals) (statePtr : Int) : Prop :=
  previousGuard state statePtr = true →
    BV.binaryTotal 32 .sub
        (PutByte.cell state (statePtr + DeflateState.prevLength)) 1 ≤
      PutByte.cell state (statePtr + DeflateState.lookahead)

/-- A current match of at least `MIN_MATCH` must fit the live lookahead after
discounting the byte retained by the lazy parser.  -/
def CurrentMatchRoom (state : Globals) (statePtr : Int) : Prop :=
  BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.matchLength)) = true →
    BV.binaryTotal 32 .sub
        (PutByte.cell state (statePtr + DeflateState.matchLength)) 1 ≤
      PutByte.cell state (statePtr + DeflateState.lookahead)

/-- A current match can become the lazy parser's previous match only after at
least one input position has been advanced.  This rules out wrapping the
source-level `strstart - 1` address at the first position. -/
def CurrentMatchStartReady (state : Globals) (statePtr : Int) : Prop :=
  BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.matchLength)) = true →
    0 < PutByte.cell state (statePtr + DeflateState.strstart)

def FlushSiteReady (state : Globals) (statePtr strm last : Int) : Prop :=
  LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateRle.FlushSiteReady
      state statePtr strm last ∧
    PrevLengthBound state statePtr ∧
    ∀ after,
      LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.FlushTrace
          state after statePtr strm last →
        PrevLengthBound after statePtr

def insertCurrentEffect (state : Globals) (statePtr : Int) : Int × Globals :=
  let reset := state.setVar "hash_head" 0
  if BV.relation 32 .ule 3
      (PutByte.cell reset (statePtr + DeflateState.lookahead)) then
    let outcome :=
      LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString.effect reset statePtr
        (PutByte.cell reset (statePtr + DeflateState.strstart))
    (outcome.1, outcome.2.setVar "hash_head" outcome.1)
  else
    (0, reset)

def findCurrentPrepared (state : Globals) (statePtr : Int) : Globals :=
  let inserted := (insertCurrentEffect state statePtr).2
  let withPreviousLength :=
    PutByte.setCell inserted (statePtr + DeflateState.prevLength)
      (PutByte.cell inserted (statePtr + DeflateState.matchLength))
  let withPreviousMatch :=
    PutByte.setCell withPreviousLength (statePtr + DeflateState.prevMatch)
      (PutByte.cell withPreviousLength (statePtr + DeflateState.matchStart))
  PutByte.setCell withPreviousMatch (statePtr + DeflateState.matchLength) 2

def longestGuard (state : Globals) (statePtr : Int) : Bool :=
  decide (state.vars "hash_head" ≠ 0) &&
    BV.relation 32 .ult
      (PutByte.cell state (statePtr + DeflateState.prevLength))
      (PutByte.cell state (statePtr + DeflateState.maxLazyMatch)) &&
    BV.relation 32 .ule
      (BV.binaryTotal 32 .sub
        (PutByte.cell state (statePtr + DeflateState.strstart))
        (state.vars "hash_head"))
      (BV.binaryTotal 32 .sub
        (PutByte.cell state (statePtr + DeflateState.wSize)) 262)

def filteredGuard (state : Globals) (statePtr : Int) : Bool :=
  BV.relation 32 .ule
      (PutByte.cell state (statePtr + DeflateState.matchLength)) 5 &&
    (decide
        (PutByte.cell state (statePtr + DeflateState.strategy) =
          Constants.Z_FILTERED) ||
      (BV.relation 32 .eq
          (PutByte.cell state (statePtr + DeflateState.matchLength)) 3 &&
        BV.relation 32 .ult 4096
          (BV.binaryTotal 32 .sub
            (PutByte.cell state (statePtr + DeflateState.strstart))
            (PutByte.cell state (statePtr + DeflateState.matchStart)))))

def findCurrentEffect (state : Globals) (statePtr : Int) : Globals :=
  let prepared := findCurrentPrepared state statePtr
  if longestGuard prepared statePtr then
    let outcome :=
      LHL.Bench.Clib.Zlib.IntermediateSpecs.LongestMatch.effect prepared statePtr
        (prepared.vars "hash_head")
    let withResult := outcome.2.setVar "match_len" outcome.1
    let matched :=
      PutByte.setCell withResult (statePtr + DeflateState.matchLength) outcome.1
    if filteredGuard matched statePtr then
      PutByte.setCell matched (statePtr + DeflateState.matchLength) 2
    else
      matched
  else
    prepared

/-- Globals-local lazy-parser history required when a suspended `compress2`
call re-enters the slow strategy.  The final clauses constrain the current
match because `findCurrentEffect` copies it into the previous-match fields;
facts about the entry-time previous match alone are insufficient. -/
def SlowEntryHistoryReady (state : Globals) (statePtr : Int) : Prop :=
  (BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.lookahead)) = true →
    PutByte.cell state (statePtr + DeflateState.insert) = 0) ∧
  (BV.relation 32 .ule 3
      (PutByte.cell state (statePtr + DeflateState.matchLength)) = true →
    let distance := BV.binaryTotal 32 .sub
      (BV.binaryTotal 32 .sub
        (PutByte.cell state (statePtr + DeflateState.strstart)) 1)
      (PutByte.cell state (statePtr + DeflateState.matchStart))
    1 ≤ distance ∧ distance < 65536) ∧
  (PutByte.cell state (statePtr + DeflateState.matchAvailable) ≠ 0 →
    let address := PutByte.cell state (statePtr + DeflateState.window) +
      PutByte.cell state (statePtr + DeflateState.strstart) - 1
    0 < PutByte.cell state (statePtr + DeflateState.strstart) ∧
      RegionValid state address 1 ∧
      0 ≤ PutByte.cell state address ∧ PutByte.cell state address < 256) ∧
  CurrentMatchRoom state statePtr ∧
  CurrentMatchStartReady state statePtr

def FindCurrentPost
    (before : Globals) (statePtr : Int) (after : Globals) : Prop :=
  after = findCurrentEffect before statePtr

def FindCurrentReady (state : Globals) (statePtr : Int) : Prop :=
  let reset := state.setVar "hash_head" 0
  (if BV.relation 32 .ule 3
      (PutByte.cell reset (statePtr + DeflateState.lookahead)) then
    LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString.Ready reset statePtr
        (PutByte.cell reset (statePtr + DeflateState.strstart)) ∧
      PutByte.cell state (statePtr + DeflateState.insert) = 0
  else
    True) ∧
  let prepared := findCurrentPrepared state statePtr
  if longestGuard prepared statePtr then
    LHL.Bench.Clib.Zlib.IntermediateSpecs.LongestMatch.Ready prepared statePtr
      (prepared.vars "hash_head")
  else
    True

def previousTallied (state : Globals) (statePtr : Int) : Globals :=
  let outcome := TrTally.effect state statePtr
    (BV.binaryTotal 32 .sub
      (BV.binaryTotal 32 .sub
        (PutByte.cell state (statePtr + DeflateState.strstart)) 1)
      (PutByte.cell state (statePtr + DeflateState.prevMatch)))
    (BV.binaryTotal 32 .sub
      (PutByte.cell state (statePtr + DeflateState.prevLength)) 3)
  outcome.2.setVar "block_full" outcome.1

def insertPreviousSetup (state : Globals) (statePtr : Int) : Globals :=
  let withMaximum := state.setVar "max_insert"
    (BV.binaryTotal 32 .sub
      (BV.binaryTotal 32 .add
        (PutByte.cell state (statePtr + DeflateState.strstart))
        (PutByte.cell state (statePtr + DeflateState.lookahead))) 3)
  let shortened :=
    PutByte.setCell withMaximum (statePtr + DeflateState.lookahead)
      (BV.binaryTotal 32 .sub
        (PutByte.cell withMaximum (statePtr + DeflateState.lookahead))
        (BV.binaryTotal 32 .sub
          (PutByte.cell withMaximum (statePtr + DeflateState.prevLength)) 1))
  let remaining :=
    PutByte.setCell shortened (statePtr + DeflateState.prevLength)
      (BV.binaryTotal 32 .sub
        (PutByte.cell shortened (statePtr + DeflateState.prevLength)) 2)
  remaining.setVar "inserting" 1

def insertPreviousStep (state : Globals) (statePtr : Int) : Globals :=
  let advanced :=
    PutByte.setCell state (statePtr + DeflateState.strstart)
      (BV.binaryTotal 32 .add
        (PutByte.cell state (statePtr + DeflateState.strstart)) 1)
  let inserted :=
    if BV.relation 32 .ule
        (PutByte.cell advanced (statePtr + DeflateState.strstart))
        (advanced.vars "max_insert") then
      let outcome :=
        LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString.effect advanced statePtr
          (PutByte.cell advanced (statePtr + DeflateState.strstart))
      outcome.2.setVar "hash_head" outcome.1
    else
      advanced
  let remaining :=
    PutByte.setCell inserted (statePtr + DeflateState.prevLength)
      (BV.binaryTotal 32 .sub
        (PutByte.cell inserted (statePtr + DeflateState.prevLength)) 1)
  if PutByte.cell remaining (statePtr + DeflateState.prevLength) = 0 then
    remaining.setVar "inserting" 0
  else
    remaining

inductive InsertPreviousReachable
    (start : Globals) (statePtr : Int) : Globals → Prop where
  | initial : InsertPreviousReachable start statePtr start
  | next {current}
      (reachable : InsertPreviousReachable start statePtr current)
      (running : current.vars "inserting" = 1) :
      InsertPreviousReachable start statePtr
        (insertPreviousStep current statePtr)

def insertPreviousFinished (state : Globals) (statePtr : Int) : Globals :=
  let unavailable :=
    PutByte.setCell state (statePtr + DeflateState.matchAvailable) 0
  let reset :=
    PutByte.setCell unavailable (statePtr + DeflateState.matchLength) 2
  PutByte.setCell reset (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .add
      (PutByte.cell reset (statePtr + DeflateState.strstart)) 1)

def PreviousMatchPost
    (before : Globals) (statePtr : Int) (after : Globals) : Prop :=
  let start := insertPreviousSetup (previousTallied before statePtr) statePtr
  ∃ stopped,
    InsertPreviousReachable start statePtr stopped ∧
      stopped.vars "inserting" ≠ 1 ∧
      after = insertPreviousFinished stopped statePtr

def InsertPreviousLoopReady (start : Globals) (statePtr : Int) : Prop :=
  ∀ current,
    InsertPreviousReachable start statePtr current →
      if current.vars "inserting" = 1 then
        let advanced :=
          PutByte.setCell current (statePtr + DeflateState.strstart)
            (BV.binaryTotal 32 .add
              (PutByte.cell current (statePtr + DeflateState.strstart)) 1)
        if BV.relation 32 .ule
            (PutByte.cell advanced (statePtr + DeflateState.strstart))
            (advanced.vars "max_insert") then
          LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString.Ready advanced statePtr
            (PutByte.cell advanced (statePtr + DeflateState.strstart))
        else
          True
      else
        True

def PreviousMatchSitesReady
    (state : Globals) (statePtr strm : Int) : Prop :=
  let distance :=
    BV.binaryTotal 32 .sub
      (BV.binaryTotal 32 .sub
        (PutByte.cell state (statePtr + DeflateState.strstart)) 1)
      (PutByte.cell state (statePtr + DeflateState.prevMatch))
  let length :=
    BV.binaryTotal 32 .sub
      (PutByte.cell state (statePtr + DeflateState.prevLength)) 3
  /- `_tr_tally` stores the distance in two bytes.  A nonzero 32-bit distance
  alone is insufficient: 65536 would be serialized and read back as zero. -/
  (1 ≤ distance ∧ distance < 65536) ∧
    TrTally.Ready state statePtr distance length ∧
    InsertPreviousLoopReady
      (insertPreviousSetup (previousTallied state statePtr) statePtr)
      statePtr ∧
    ∀ emitted,
      PreviousMatchPost state statePtr emitted →
        (if emitted.vars "block_full" = 0 then
          True
        else
          FlushSiteReady emitted statePtr strm 0) ∧
          DeflateStored.BufferProgress state emitted strm

inductive PreviousMatchContinues
    (before : Globals) (statePtr strm : Int) : Globals → Prop where
  | direct {emitted}
      (post : PreviousMatchPost before statePtr emitted)
      (notFull : emitted.vars "block_full" = 0) :
      PreviousMatchContinues before statePtr strm emitted
  | flushed {emitted final}
      (post : PreviousMatchPost before statePtr emitted)
      (full : emitted.vars "block_full" ≠ 0)
      (trace :
        LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.FlushTrace
          emitted final statePtr strm 0)
      (outputNonempty : PutByte.cell final (strm + ZStream.availOut) ≠ 0) :
      PreviousMatchContinues before statePtr strm final

def pendingLiteralAddress (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (statePtr + DeflateState.window) +
    PutByte.cell state (statePtr + DeflateState.strstart) - 1

def PendingLiteralReady (state : Globals) (statePtr : Int) : Prop :=
  let address := pendingLiteralAddress state statePtr
  PutByte.ValidRead state address 1 ∧
    0 ≤ PutByte.cell state address ∧
    PutByte.cell state address < 256 ∧
    TrTally.Ready state statePtr 0 (PutByte.cell state address)

def pendingTallied (state : Globals) (statePtr : Int) : Globals :=
  let outcome := TrTally.effect state statePtr 0
    (PutByte.cell state (pendingLiteralAddress state statePtr))
  outcome.2.setVar "block_full" outcome.1

def pendingAdvanced (state : Globals) (statePtr : Int) : Globals :=
  let advanced :=
    PutByte.setCell state (statePtr + DeflateState.strstart)
      (BV.binaryTotal 32 .add
        (PutByte.cell state (statePtr + DeflateState.strstart)) 1)
  PutByte.setCell advanced (statePtr + DeflateState.lookahead)
    (BV.binaryTotal 32 .sub
      (PutByte.cell advanced (statePtr + DeflateState.lookahead)) 1)

def PendingReturnLayoutReady
    (state : Globals) (statePtr strm : Int) : Prop :=
  let tallied := pendingTallied state statePtr
  FillWindow.CoreReady (pendingAdvanced tallied statePtr) statePtr ∧
    DeflateStored.ResumeLayout (pendingAdvanced tallied statePtr) statePtr ∧
    DeflateStored.PendingCursorReady (pendingAdvanced tallied statePtr) statePtr ∧
    ∀ flushed,
      LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.FlushTrace
          tallied flushed statePtr strm 0 →
        FillWindow.CoreReady (pendingAdvanced flushed statePtr) statePtr ∧
          DeflateStored.ResumeLayout (pendingAdvanced flushed statePtr) statePtr ∧
          DeflateStored.PendingCursorReady
            (pendingAdvanced flushed statePtr) statePtr

def PendingLiteralSitesReady
    (state : Globals) (statePtr strm : Int) : Prop :=
  LazyBounds state statePtr ∧
    PendingLiteralReady state statePtr ∧
    let tallied := pendingTallied state statePtr
    (if tallied.vars "block_full" = 0 then
      True
    else
      FlushSiteReady tallied statePtr strm 0) ∧
      DeflateStored.BufferProgress state tallied strm ∧
      DeflateStored.BufferProgress state (pendingAdvanced tallied statePtr) strm ∧
      (∀ flushed,
        LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.FlushTrace
            tallied flushed statePtr strm 0 →
          DeflateStored.BufferProgress flushed
            (pendingAdvanced flushed statePtr) strm) ∧
      PendingReturnLayoutReady state statePtr strm

inductive PendingLiteralContinues
    (before : Globals) (statePtr strm : Int) : Globals → Prop where
  | direct
      (notFull : (pendingTallied before statePtr).vars "block_full" = 0)
      (outputNonempty :
        PutByte.cell (pendingAdvanced (pendingTallied before statePtr) statePtr)
          (strm + ZStream.availOut) ≠ 0) :
      PendingLiteralContinues before statePtr strm
        (pendingAdvanced (pendingTallied before statePtr) statePtr)
  | flushed {flushed}
      (full : (pendingTallied before statePtr).vars "block_full" ≠ 0)
      (trace :
        LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.FlushTrace
          (pendingTallied before statePtr) flushed statePtr strm 0)
      (outputNonempty :
        PutByte.cell (pendingAdvanced flushed statePtr)
          (strm + ZStream.availOut) ≠ 0) :
      PendingLiteralContinues before statePtr strm
        (pendingAdvanced flushed statePtr)

def delayEffect (state : Globals) (statePtr : Int) : Globals :=
  let available :=
    PutByte.setCell state (statePtr + DeflateState.matchAvailable) 1
  let advanced :=
    PutByte.setCell available (statePtr + DeflateState.strstart)
      (BV.binaryTotal 32 .add
        (PutByte.cell available (statePtr + DeflateState.strstart)) 1)
  PutByte.setCell advanced (statePtr + DeflateState.lookahead)
    (BV.binaryTotal 32 .sub
      (PutByte.cell advanced (statePtr + DeflateState.lookahead)) 1)

def LazySitesReady (state : Globals) (statePtr strm : Int) : Prop :=
  (if previousGuard state statePtr then
    PreviousMatchSitesReady state statePtr strm
  else if PutByte.cell state (statePtr + DeflateState.matchAvailable) ≠ 0 then
    PendingLiteralSitesReady state statePtr strm
  else
    LazyBounds state statePtr) ∧
      (previousGuard state statePtr = false →
        PutByte.cell state (statePtr + DeflateState.matchAvailable) = 0 →
        DeflateStored.BufferProgress state (delayEffect state statePtr) strm)

inductive LazyContinues
    (before : Globals) (statePtr strm : Int) : Globals → Prop where
  | previous {after}
      (selected : previousGuard before statePtr = true)
      (continued : PreviousMatchContinues before statePtr strm after) :
      LazyContinues before statePtr strm after
  | pending {after}
      (rejected : previousGuard before statePtr = false)
      (available :
        PutByte.cell before (statePtr + DeflateState.matchAvailable) ≠ 0)
      (continued : PendingLiteralContinues before statePtr strm after) :
      LazyContinues before statePtr strm after
  | delayed
      (rejected : previousGuard before statePtr = false)
      (unavailable :
        PutByte.cell before (statePtr + DeflateState.matchAvailable) = 0) :
      LazyContinues before statePtr strm (delayEffect before statePtr)

def FindCurrentSitesReady
    (state : Globals) (statePtr strm : Int) : Prop :=
  LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow.ActiveLiteralBytes
      state statePtr ∧
    FindCurrentReady state statePtr ∧
    LazySitesReady (findCurrentEffect state statePtr) statePtr strm ∧
    DeflateStored.BufferProgress state (findCurrentEffect state statePtr) strm

inductive LoopStep (statePtr strm flush : Int) : Globals → Globals → Prop where
  | direct {before found after}
      (running : before.vars "running" = 1)
      (large : BV.relation 32 .ult
        (PutByte.cell before (statePtr + DeflateState.lookahead)) 262 = false)
      (foundPost : FindCurrentPost before statePtr found)
      (continued : LazyContinues found statePtr strm after) :
      LoopStep statePtr strm flush before after
  | afterFill {before filled found after}
      (running : before.vars "running" = 1)
      (small : BV.relation 32 .ult
        (PutByte.cell before (statePtr + DeflateState.lookahead)) 262 = true)
      (filledPost : FillWindow.Post before filled statePtr)
      (notEarly : ¬
        (BV.relation 32 .ult
            (PutByte.cell filled (statePtr + DeflateState.lookahead)) 262 = true ∧
          flush = Constants.Z_NO_FLUSH))
      (nonempty : PutByte.cell filled (statePtr + DeflateState.lookahead) ≠ 0)
      (foundPost : FindCurrentPost filled statePtr found)
      (continued : LazyContinues found statePtr strm after) :
      LoopStep statePtr strm flush before after
  | stopped {before filled}
      (running : before.vars "running" = 1)
      (small : BV.relation 32 .ult
        (PutByte.cell before (statePtr + DeflateState.lookahead)) 262 = true)
      (filledPost : FillWindow.Post before filled statePtr)
      (notEarly : ¬
        (BV.relation 32 .ult
            (PutByte.cell filled (statePtr + DeflateState.lookahead)) 262 = true ∧
          flush = Constants.Z_NO_FLUSH))
      (empty : PutByte.cell filled (statePtr + DeflateState.lookahead) = 0) :
      LoopStep statePtr strm flush before (filled.setVar "running" 0)

inductive LoopHeadReachable
    (before : Globals) (statePtr strm flush : Int) : Globals → Prop where
  | initial :
      LoopHeadReachable before statePtr strm flush
        ((before.setVar "strm"
          (PutByte.cell before (statePtr + DeflateState.strm))).setVar "running" 1)
  | next {current after}
      (reachable :
        LoopHeadReachable before statePtr strm flush current)
      (step : LoopStep statePtr strm flush current after) :
      LoopHeadReachable before statePtr strm flush after

def finalLiteralEffect (state : Globals) (statePtr : Int) : Globals :=
  if PutByte.cell state (statePtr + DeflateState.matchAvailable) ≠ 0 then
    let tallied := pendingTallied state statePtr
    PutByte.setCell tallied (statePtr + DeflateState.matchAvailable) 0
  else
    state

def FinalLiteralSitesReady (state : Globals) (statePtr : Int) : Prop :=
  LazyBounds state statePtr ∧
    if PutByte.cell state (statePtr + DeflateState.matchAvailable) ≠ 0 then
      PendingLiteralReady state statePtr
    else
      True

def tailInserted (state : Globals) (statePtr : Int) : Globals :=
  let finalized := finalLiteralEffect state statePtr
  if PutByte.cell finalized (statePtr + DeflateState.strstart) < 2 then
    PutByte.setCell finalized (statePtr + DeflateState.insert)
      (PutByte.cell finalized (statePtr + DeflateState.strstart))
  else
    PutByte.setCell finalized (statePtr + DeflateState.insert) 2

def TailSitesReady
    (state : Globals) (statePtr strm flush : Int) : Prop :=
  FinalLiteralSitesReady state statePtr ∧
    let inserted := tailInserted state statePtr
    FillWindow.CoreReady inserted statePtr ∧
    DeflateStored.ResumeLayout inserted statePtr ∧
    DeflateStored.PendingCursorReady inserted statePtr ∧
    (if flush = Constants.Z_FINISH then
      FlushSiteReady inserted statePtr strm 1
    else if PutByte.cell inserted (statePtr + DeflateState.symNext) ≠ 0 then
      FlushSiteReady inserted statePtr strm 0
    else
      LazyBounds inserted statePtr) ∧
        DeflateStored.BufferProgress state inserted strm

def IterationSitesReady
    (state : Globals) (statePtr strm flush : Int) : Prop :=
  FillWindow.CoreReady state statePtr ∧
    DeflateStored.ResumeLayout state statePtr ∧
    DeflateStored.PendingCursorReady state statePtr ∧
    LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow.SymbolLayout state statePtr ∧
    LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow.StrategyBufferLayout
      state statePtr ∧
    (if state.vars "running" = 1 then
      if BV.relation 32 .ult
          (PutByte.cell state (statePtr + DeflateState.lookahead)) 262 then
        FillWindow.Ready state statePtr ∧
          ∀ filled,
            FillWindow.Post state filled statePtr →
              (if
                  BV.relation 32 .ult
                      (PutByte.cell filled
                        (statePtr + DeflateState.lookahead)) 262 = true ∧
                    flush = Constants.Z_NO_FLUSH then
                LazyBounds filled statePtr
              else if
                  PutByte.cell filled (statePtr + DeflateState.lookahead) = 0 then
                True
              else
                FindCurrentSitesReady filled statePtr strm) ∧
                DeflateStored.ResumeLayout filled statePtr ∧
                DeflateStored.PendingCursorReady filled statePtr ∧
                DeflateStored.BufferProgress state filled strm
      else
        FindCurrentSitesReady state statePtr strm
    else
      TailSitesReady state statePtr strm flush)

def SlowSafety (before : Globals) (statePtr flush : Int) : Prop :=
  let strm := PutByte.cell before (statePtr + DeflateState.strm)
  ∀ current,
    LoopHeadReachable before statePtr strm flush current →
      IterationSitesReady current statePtr strm flush

def UnchangedOutside (before after : Globals) (statePtr : Int) : Prop :=
  LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff.UnchangedOutside
    before after statePtr

def entered (state : Globals) (statePtr flush : Int) : Globals :=
  state.setVars
    ["state_ptr", "flush", "strm", "running", "hash_head", "match_len",
      "block_full", "max_insert", "inserting", "block_buf", "stored_len"]
    [statePtr, flush, 0, 0, 0, 0, 0, 0, 0, 0, 0]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def BackendResume (state : Globals) (statePtr flush : Int) : Prop :=
  if PutByte.cell state (statePtr + DeflateState.level) = 0 then
    DeflateStored.ApiReady state statePtr flush ∧
      DeflateStored.LayoutReady state statePtr ∧
      DeflateStored.CounterReady state statePtr ∧
      DeflateStored.WindowReady state statePtr ∧
      DeflateStored.PendingReady state statePtr ∧
      DeflateStored.BufferSafety state statePtr
  else if PutByte.cell state (statePtr + DeflateState.strategy) =
      Constants.Z_HUFFMAN_ONLY then
    0 < PutByte.cell state (statePtr + DeflateState.level) ∧
      FillWindow.HuffmanBackendReady state statePtr ∧
      FillWindow.HuffmanBitLengthFrequenciesReset state statePtr ∧
      PutByte.cell state (statePtr + DeflateState.matchesField) = 0
  else if PutByte.cell state (statePtr + DeflateState.strategy) = Constants.Z_RLE then
    0 < PutByte.cell state (statePtr + DeflateState.level) ∧
      FillWindow.HuffmanBackendReady state statePtr ∧
      FillWindow.HuffmanBitLengthFrequenciesReset state statePtr ∧
      DeflateRle.MatchBound state statePtr
  else if BV.relation 32 .ule
      (PutByte.cell state (statePtr + DeflateState.level)) 3 then
    0 < PutByte.cell state (statePtr + DeflateState.level) ∧
      FillWindow.HuffmanBackendReady state statePtr ∧
      FillWindow.HuffmanBitLengthFrequenciesReset state statePtr ∧
      DeflateFast.MatchBound state statePtr ∧
      FillWindow.ReachableHashBeforeCutoff state statePtr ∧
      FillWindow.Window15Geometry state statePtr ∧
      FillWindow.ReachableHashBeforeFrontier state statePtr ∧
      DeflateSlow.DirectInsertReady state statePtr ∧
      DeflateSlow.FallbackMatchReady state statePtr
  else
    0 < PutByte.cell state (statePtr + DeflateState.level) ∧
      FillWindow.HuffmanBackendReady state statePtr ∧
      FillWindow.HuffmanBitLengthFrequenciesReset state statePtr ∧
      DeflateSlow.LazyBounds state statePtr ∧
      DeflateSlow.SlowEntryHistoryReady state statePtr ∧
      FillWindow.ReachableHashBeforeCutoff state statePtr ∧
      FillWindow.Window15Geometry state statePtr ∧
      FillWindow.ReachableHashBeforeFrontier state statePtr

def Compress2Resume (state : Globals) (statePtr flush : Int) : Prop :=
  ResumeStructural state statePtr ∧
    PutByte.cell state (statePtr + DeflateState.status) ≠ DeflateState.INIT_STATE ∧
    FillWindow.PendingBitsQuiescent state statePtr ∧
    BackendResume (FillWindow.resumeBackendState state statePtr) statePtr flush

/-- Source bytes which still require block representation.  -/
def roundTripRemainingInput (state : Globals) (statePtr : Int) : Int :=
  DeflateStored.backlogLength state statePtr +
    PutByte.cell state (statePtr + DeflateState.lookahead) +
    DeflateStored.availableIn state statePtr + state.vars "source_len"

/-- Inductive source credit used at a strategy dispatch.  It reserves a
complete stored-block fallback for every unrepresented source byte plus the
four-byte wrapper footer.  Once the driver has entered `FINISH_STATE`, all
source has been represented and only a still-positive wrapper needs its
footer reserve. -/
structure RoundTripCreditReady (state : Globals) (statePtr : Int) : Prop where
  litBufsizeCanonical :
    PutByte.cell state (statePtr + DeflateState.litBufsize) = 16384
  windowSizeCanonical :
    PutByte.cell state (statePtr + DeflateState.wSize) = 32768
  sourceLengthNonnegative : 0 ≤ state.vars "source_len"
  remainingNonnegative : 0 ≤ roundTripRemainingInput state statePtr
  remainingLeOriginal :
    roundTripRemainingInput state statePtr ≤
      let strm := PutByte.cell state (statePtr + DeflateState.strm)
      PutByte.cell state (strm + ZStream.totalIn) +
        PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len"
  finishedRemaining :
    PutByte.cell state (statePtr + DeflateState.status) = DeflateState.FINISH_STATE →
      roundTripRemainingInput state statePtr = 0
  accounted :
    let strm := PutByte.cell state (statePtr + DeflateState.strm)
    PutByte.cell state (strm + ZStream.totalOut) +
        PutByte.cell state
          (PutByte.cell state (strm + ZStream.state) + DeflateState.pending) +
        roundTripBufferedByteCredit state statePtr +
        (if PutByte.cell state (statePtr + DeflateState.status) =
            DeflateState.FINISH_STATE then
          if 0 < PutByte.cell state (statePtr + DeflateState.wrap) then 4 else 0
        else roundTripRemainingInput state statePtr +
          5 * roundTripBlockCount (roundTripRemainingInput state statePtr) +
          4) ≤
      TCB.compressBound
        (PutByte.cell state (strm + ZStream.totalIn) +
          PutByte.cell state (strm + ZStream.availIn) +
          state.vars "source_len")

/-- Persistent strict producer credit at a strategy/driver boundary.

Unlike `RoundTripOutputReady`, the strict inequality includes bytes which are
still pending and the possible partial byte in the bit buffer.  Consequently
`flush_pending` preserves this quantity even when it moves the entire pending
suffix to the public output cursor.  The non-strict source accounting remains
available through `credit`; -/
structure RoundTripCreditReadyStrict (state : Globals) (statePtr : Int) : Prop where
  credit : RoundTripCreditReady state statePtr
  producedCreditStrict :
    let strm := PutByte.cell state (statePtr + DeflateState.strm)
    PutByte.cell state (strm + ZStream.totalOut) +
          PutByte.cell state
            (PutByte.cell state (strm + ZStream.state) + DeflateState.pending) +
          roundTripBufferedByteCredit state statePtr <
      TCB.compressBound
        (PutByte.cell state (strm + ZStream.totalIn) +
          PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len")
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def DriverPendingUInt32 (state : Globals) (statePtr : Int) : Prop :=
  FillWindow.UInt32 (PutByte.cell state (statePtr + DeflateState.pending))

def FinishSymbolReady (state : Globals) (statePtr : Int) : Prop :=
  PutByte.cell state (statePtr + DeflateState.status) = DeflateState.FINISH_STATE →
    PutByte.cell state (statePtr + DeflateState.level) ≠ 0 →
    PutByte.cell state (statePtr + DeflateState.symNext) = 0

def DriverResumeBoundary (state : Globals) (statePtr : Int) : Prop :=
  DriverPendingUInt32 state statePtr ∧ FinishSymbolReady state statePtr
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Output information retained for the public driver's pending-copy step.
The stored backend reconstructs that call from its `Compress2Resume` branch;
the four Huffman-based backends additionally retain their output slice and its
separation from the persistent Huffman storage. -/
def DriverOutputSliceReady (state : Globals) (statePtr : Int) : Prop :=
  if PutByte.cell state (statePtr + DeflateState.level) = 0 then True
  else
    FillWindow.OutputSliceReady state statePtr
        (PutByte.cell state (statePtr + DeflateState.strm)) ∧
      PutByte.cell state (statePtr + DeflateState.symNext) = 0
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Blocks whose five-byte overhead must be amortized against source bytes.
The last block has its own five-byte reserve in the public `compressBound`
argument, so a sealed history does not charge it a second time. -/
def chargedBlocks (blocks : Nat) (terminal : Bool) : Int :=
  if terminal then Int.ofNat (blocks - 1) else Int.ofNat blocks

/-- `extraBytes` records exactly the accumulated surcharge beyond the ordinary
five-byte charge of blocks whose stored source pointer was unavailable.  Carrying the scalar alone would let a later consumer silently assume it is
covered by `compressBound`. -/
structure ProducerCostAccounting (plainLength finish blocks : Nat)
    (terminal : Bool) where
  extraBytes : Int
  extraBytesNonnegative : 0 ≤ extraBytes
  encodedBytesBound :
    Int.ofNat ((finish + 7) / 8) ≤
      Int.ofNat plainLength + 5 * Int.ofNat blocks + extraBytes
  sourceAmortized : ∀ remaining : Int, 0 ≤ remaining →
    5 * chargedBlocks blocks terminal + extraBytes +
        5 * (remaining / 16383) ≤
      (Int.ofNat plainLength + remaining) / 4096 +
      (Int.ofNat plainLength + remaining) / 16384 +
      (Int.ofNat plainLength + remaining) / 33554432 + 2

/-- Source partition retained alongside producer accounting.

A
non-final ordinary block consumes one 16383-byte unit, while a null-buffer
block consumes one 32507-byte unit and may contribute at most two surcharge
bytes.  -/
structure ProducerAggregate (plainLength blocks : Nat) (terminal : Bool)
    (extraBytes : Int) where
  ordinaryUnits : Int
  nullUnits : Int
  plainBytes : Int
  ordinaryUnitsNonnegative : 0 ≤ ordinaryUnits
  nullUnitsNonnegative : 0 ≤ nullUnits
  partition :
    16383 * ordinaryUnits + 32507 * nullUnits ≤ plainBytes
  plainEq : Int.ofNat plainLength = plainBytes
  chargedEq : chargedBlocks blocks terminal = ordinaryUnits + nullUnits
  extraBound : extraBytes ≤
    2 * nullUnits + (if terminal then 2 else 0)

/-- Globals-level specialization of the pure producer trace.  `plain` contains
only input committed to complete DEFLATE blocks; it may be a strict prefix of
the input already consumed into an open block.  Only a terminal history must
cover all consumed input. -/
structure ProducerHistoryWitness (state : Globals) (strm : Int)
    (terminal : Bool) where
  plain : List Nat
  finish : Nat
  blocks : Nat
  logicalBytes : LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.IntBytes
    (logicalOutput state strm)
  inputBytes : LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.IntBytes
    (consumedInput state strm)
  continuationValid : (continuation state strm).Valid
  trace : LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.DeflateSemanticTrace.ProducerHistory
    (continuation state strm).bits 0 [] finish plain blocks terminal
  accounting : ProducerCostAccounting plain.length finish blocks terminal
  aggregate : ProducerAggregate plain.length blocks terminal accounting.extraBytes
  consumedPrefix : ∃ uncommitted,
    LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.intsToNats (consumedInput state strm) =
      plain ++ uncommitted
  terminalComplete : terminal = true →
    LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.intsToNats (consumedInput state strm) = plain

/-- Existence of a concrete pure trace for the current producer state. -/
def DeflateCodec.ProducerHistory (state : Globals) (strm : Int) (terminal : Bool) : Prop :=
  Nonempty (ProducerHistoryWitness state strm terminal)

/-- Semantic phase of the producer, kept independent of the public return
code.  In particular, zlib may have emitted its final raw block while still
returning `Z_OK` because wrapper bytes remain in the pending buffer. -/
inductive ProducerPhase where
  | open
  | sealed
  | done
  deriving DecidableEq

/-- A phase-indexed producer history.  `sealed` records that the final raw
DEFLATE block exists even if public output is still pending.  `done` adds the
concrete fact distinguishing the public `Z_STREAM_END` state. -/
def ProducerState (state : Globals) (strm : Int) : ProducerPhase → Prop
  | .open => DeflateCodec.ProducerHistory state strm false
  | .sealed => DeflateCodec.ProducerHistory state strm true
  | .done =>
      DeflateCodec.ProducerHistory state strm true ∧
        PutByte.cell state
          (PutByte.cell state (strm + ZStream.state) + DeflateState.pending) = 0
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Total input of the enclosing `compress2` call, reconstructed at a call to
`deflate`.  `source_len` is the input not yet installed in the stream. -/
def originalInput (state : Globals) (statePtr : Int) : Int :=
  let strm := PutByte.cell state (statePtr + DeflateState.strm)
  PutByte.cell state (strm + ZStream.totalIn) +
    PutByte.cell state (strm + ZStream.availIn) + state.vars "source_len"

/-- Bytes already visible to the caller. -/
def publicBytes (state : Globals) (strm : Int) : Int :=
  PutByte.cell state (strm + ZStream.totalOut)

/-- Credit for the partial output byte represented by a nonempty bit buffer
but not yet counted in `pending`. -/
abbrev bufferedByteCredit (state : Globals) (statePtr : Int) : Int :=
  IntermediateSpecs.DeflateSlow.roundTripBufferedByteCredit state statePtr

/-- Input which has not yet been represented by a completed DEFLATE block.
The window backlog has already contributed to `total_in`, whereas
`source_len` has not yet been installed in the zlib stream. -/
abbrev storedRemainingInput (state : Globals) (statePtr : Int) : Int :=
  IntermediateSpecs.DeflateSlow.roundTripRemainingInput state statePtr

/-- The strict companion used across pending-buffer drains. -/
abbrev StoredOutputReadyStrict :=
  IntermediateSpecs.DeflateSlow.RoundTripCreditReadyStrict

/-- Result-sensitive bound exported by one concrete strategy call.

The original version quantified over an arbitrary `original` and arbitrary
incoming reserve.  That made the contract false: choosing zero reserve at an
already saturated public cursor would require a strategy returning `Z_OK` to
create positive slack from no source-accounting hypothesis.  -/
structure StrategyOutputCredit (before after : Globals) (statePtr result : Int) :
    Prop where
  originalPreserved : originalInput after statePtr = originalInput before statePtr
  pendingNonnegative : 0 ≤ PutByte.cell after (statePtr + DeflateState.pending)
  footerReserved :
    publicBytes after (PutByte.cell before (statePtr + DeflateState.strm)) +
        PutByte.cell after (statePtr + DeflateState.pending) +
        bufferedByteCredit after statePtr + 4 ≤
      TCB.compressBound (originalInput before statePtr)
  creditReadyAfter :
    result = DeflateState.needMore ∨ result = DeflateState.blockDone →
      IntermediateSpecs.DeflateSlow.RoundTripCreditReady after statePtr
  finishedRemaining :
    result = DeflateState.finishStarted ∨ result = DeflateState.finishDone →
      storedRemainingInput after statePtr = 0
  finishCreditReadyAfterStatus :
    result = DeflateState.finishStarted ∨ result = DeflateState.finishDone →
      IntermediateSpecs.DeflateSlow.RoundTripCreditReady
        (IntermediateSpecs.FillWindow.setField after statePtr DeflateState.status
          DeflateState.FINISH_STATE) statePtr
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
/-- Strategy results use zlib's internal block-state codes.  Both finish
results seal the raw stream; the enclosing driver may still need another
public call to drain wrapper bytes before reaching `done`. -/
def resultPhase (result : Int) : DeflateSlow.ProducerPhase :=
  if result = DeflateState.finishStarted ∨ result = DeflateState.finishDone then
    .sealed
  else
    .open

/-- Cumulative codec progress at a compression-strategy boundary. -/
structure StrategyCodecProgress
    (before after : Globals) (strm result : Int) : Prop where
  inputBase : DeflateSlow.inputBase after strm = DeflateSlow.inputBase before strm
  outputBase : DeflateSlow.outputBase after strm = DeflateSlow.outputBase before strm
  inputExtended : ∃ newlyConsumed,
    DeflateSlow.consumedInput after strm =
      DeflateSlow.consumedInput before strm ++ newlyConsumed
  outputExtended : ∃ newlyProduced,
    DeflateSlow.publicOutput after strm =
      DeflateSlow.publicOutput before strm ++ newlyProduced
  history : DeflateSlow.ProducerState before strm .open →
    DeflateSlow.ProducerState after strm (resultPhase result)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def finalFlag (last : Int) : Bool := decide (last ≠ 0)

def TrFlushBlockCodec.stream (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (statePtr + DeflateState.strm)

/-- Cumulative DEFLATE bits.  This includes bytes already copied out of the
pending buffer, so histories remain meaningful across `flush_pending`. -/
def codecBits (state : Globals) (statePtr : Int) : List Nat :=
  (DeflateSlow.continuation state (TrFlushBlockCodec.stream state statePtr)).bits

/-- Physical bytes still owned by the compressor, including a possible
partial byte in `bi_buf`. -/
def physicalBytePotential (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (PutByte.pendingAddr statePtr) +
    DeflateSlow.roundTripBufferedByteCredit state statePtr

/-- Exact identification of a semantic raw-DEFLATE cursor with the physical
pending cursor.  -/
def CodecCursorAt (physical origin : Globals) (statePtr strm : Int)
    (cursor : Nat) : Prop :=
  physicalBytePotential physical statePtr =
    2 - PutByte.cell origin (strm + ZStream.totalOut) +
      Int.ofNat ((cursor + 7) / 8)

/-- Cumulative producer state together with the live symbol buffer.  `next`
is the plaintext obtained by applying those buffered tokens to the plaintext
of the already emitted blocks. -/
structure StrategyHistory (state : Globals) (statePtr : Int) where
  producer : DeflateSlow.ProducerHistoryWitness state (TrFlushBlockCodec.stream state statePtr)
    false
  /-- An open strategy has emitted exactly its completed-block prefix.  Tokens
  in `buffered` have not reached the bitstream yet. -/
  finishAtEnd : producer.finish = (codecBits state statePtr).length
  tokens : List IntermediateSpecs.DeflateSlow.LzToken
  next : List Nat
  buffered : DeflateSlow.BufferedTokens state statePtr tokens
  expands : IntermediateSpecs.DeflateSlow.expandTokens tokens producer.plain = some next
  consumedPrefix : ∃ uncommitted,
    IntermediateSpecs.DeflateSlow.intsToNats
        (DeflateSlow.consumedInput state (TrFlushBlockCodec.stream state statePtr)) =
      next ++ uncommitted
  /-- Concrete source bytes represented since the last block boundary. -/
  payload : List Nat
  nextEq : next = producer.plain ++ payload
  payloadLength : Int.ofNat payload.length =
    PutByte.cell state (statePtr + DeflateState.strstart) -
      PutByte.cell state (statePtr + DeflateState.blockStart)
  payloadBytes : 0 ≤ PutByte.cell state (statePtr + DeflateState.blockStart) →
    IntermediateSpecs.DeflateSlow.intsToNats (region state
      (PutByte.cell state (statePtr + DeflateState.window) +
        PutByte.cell state (statePtr + DeflateState.blockStart))
      (PutByte.cell state (statePtr + DeflateState.strstart) -
        PutByte.cell state (statePtr + DeflateState.blockStart))) = payload
  /-- The concrete window slice really contains bytes.  `payloadBytes` alone
  cannot express this: `Int.toNat` maps every negative cell to zero, whereas
  the stored emitter copies the cell modulo 256. -/
  payloadRawBytes : 0 ≤ PutByte.cell state (statePtr + DeflateState.blockStart) →
    ByteString (region state
      (PutByte.cell state (statePtr + DeflateState.window) +
        PutByte.cell state (statePtr + DeflateState.blockStart))
      (PutByte.cell state (statePtr + DeflateState.strstart) -
        PutByte.cell state (statePtr + DeflateState.blockStart)))
  bytes : ∀ byte ∈ payload, byte < 256
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Quantitative effect of one concrete RLE block flush.  `plain` is the
source span committed by this flush.  The operational flush trace separately
retains the two backpointers. -/
def FlushOutputCredit (before after : Globals)
    (statePtr strm minimum : Int) : Prop :=
  ∃ plain : Int,
    minimum ≤ plain ∧
      PutByte.cell after (strm + ZStream.totalOut) +
          PutByte.cell after (statePtr + DeflateState.pending) +
          DeflateSlow.roundTripBufferedByteCredit after statePtr ≤
        PutByte.cell before (strm + ZStream.totalOut) +
          PutByte.cell before (statePtr + DeflateState.pending) +
          DeflateSlow.roundTripBufferedByteCredit before statePtr + plain + 5 ∧
      plain + DeflateSlow.roundTripRemainingInput after statePtr =
        DeflateSlow.roundTripRemainingInput before statePtr ∧
      0 ≤ DeflateSlow.roundTripRemainingInput after statePtr ∧
      PutByte.cell after (statePtr + DeflateState.litBufsize) =
        PutByte.cell before (statePtr + DeflateState.litBufsize) ∧
      PutByte.cell after (statePtr + DeflateState.wSize) =
        PutByte.cell before (statePtr + DeflateState.wSize)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Strategy-local evidence connecting lazy-parser tally and flush sites to
semantic tokens and emitted blocks. -/
abbrev CodecReady := Globals → Int → Int → Prop

def DeflateSlowCodec.stream (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (statePtr + DeflateState.strm)

/-- Directly (enough lookahead), or after a refill
that neither returned early nor emptied the window.  -/
inductive FoundStep (statePtr flush : Int) (current found : Globals) : Prop
  | direct
      (running : current.vars "running" = 1)
      (large : BV.relation 32 .ult
        (PutByte.cell current (statePtr + DeflateState.lookahead)) 262 = false)
      (foundPost : DeflateSlow.FindCurrentPost current statePtr found)
  | afterFill {filled : Globals}
      (running : current.vars "running" = 1)
      (small : BV.relation 32 .ult
        (PutByte.cell current (statePtr + DeflateState.lookahead)) 262 = true)
      (filledPost : FillWindow.Post current filled statePtr)
      (notEarly : ¬
        (BV.relation 32 .ult
            (PutByte.cell filled (statePtr + DeflateState.lookahead)) 262 = true ∧
          flush = Constants.Z_NO_FLUSH))
      (nonempty : PutByte.cell filled (statePtr + DeflateState.lookahead) ≠ 0)
      (foundPost : DeflateSlow.FindCurrentPost filled statePtr found)

/-- Each clause is indexed by the actual reachable
source state, so a codec implementation can discharge it from the matching
`StrategyHistory` and `_tr_flush_block` plan without replaying execution.

The found state comes from a `FoundStep` of a running head, the lazy
selection (`previousGuard`, `match_available`) picks the branch, and the
block flush happens only when `_tr_tally` reported `block_full ≠ 0`.  The
record occurs only in precondition positions, so these guards weaken what a
caller must supply. -/
structure FlushCreditReady (caller : Globals) (statePtr flush : Int) : Prop where
  initialProducer : DeflateSlow.ProducerState
    (DeflateHuff.loopSetup (DeflateSlow.entered caller statePtr flush) statePtr)
    (DeflateSlowCodec.stream caller statePtr) .open
  previousRoom : ∀ {current found : Globals},
    DeflateSlow.LoopHeadReachable
        (DeflateSlow.entered caller statePtr flush) statePtr
        (DeflateSlowCodec.stream caller statePtr) flush current →
      (DeflateSlow.FindCurrentPost current statePtr found ∨
        ∃ filled, FillWindow.Post current filled statePtr ∧
          DeflateSlow.FindCurrentPost filled statePtr found) →
      DeflateSlow.PreviousMatchRoom found statePtr
  previousBalance : ∀ {current found emitted : Globals},
    DeflateSlow.LoopHeadReachable
        (DeflateSlow.entered caller statePtr flush) statePtr
        (DeflateSlowCodec.stream caller statePtr) flush current →
      FoundStep statePtr flush current found →
      DeflateSlow.previousGuard found statePtr = true →
      DeflateSlow.PreviousMatchPost found statePtr emitted →
      PutByte.cell emitted (statePtr + DeflateState.strstart) +
          PutByte.cell emitted (statePtr + DeflateState.lookahead) =
        PutByte.cell found (statePtr + DeflateState.strstart) +
          PutByte.cell found (statePtr + DeflateState.lookahead)
  previous : ∀ {current found emitted after : Globals},
    DeflateSlow.LoopHeadReachable
        (DeflateSlow.entered caller statePtr flush) statePtr
        (DeflateSlowCodec.stream caller statePtr) flush current →
      FoundStep statePtr flush current found →
      DeflateSlow.previousGuard found statePtr = true →
      DeflateSlow.PreviousMatchPost found statePtr emitted →
      emitted.vars "block_full" ≠ 0 →
      DeflateHuff.FlushTrace emitted after statePtr (DeflateSlowCodec.stream caller statePtr) 0 →
        DeflateSlow.FlushOutputCredit emitted after statePtr
            (DeflateSlowCodec.stream caller statePtr) 16383 ∧
          DeflateSlow.ProducerState after (DeflateSlowCodec.stream caller statePtr) .open
  pending : ∀ {current found after : Globals},
    DeflateSlow.LoopHeadReachable
        (DeflateSlow.entered caller statePtr flush) statePtr
        (DeflateSlowCodec.stream caller statePtr) flush current →
      FoundStep statePtr flush current found →
      DeflateSlow.previousGuard found statePtr = false →
      PutByte.cell found (statePtr + DeflateState.matchAvailable) ≠ 0 →
      (DeflateSlow.pendingTallied found statePtr).vars "block_full" ≠ 0 →
      DeflateHuff.FlushTrace (DeflateSlow.pendingTallied found statePtr) after
          statePtr (DeflateSlowCodec.stream caller statePtr) 0 →
        DeflateSlow.FlushOutputCredit
          (DeflateSlow.pendingTallied found statePtr) after statePtr
            (DeflateSlowCodec.stream caller statePtr) 16383 ∧
          DeflateSlow.ProducerState after (DeflateSlowCodec.stream caller statePtr) .open
  /-- Both
  guards are antecedents: Without `Z_FINISH` the source
  flushes only a nonempty block (`if (s->sym_next) FLUSH_BLOCK(s, 0)`), so
  `sym_next ≠ 0` is a third antecedent there. -/
  tail : ∀ {current after : Globals} {last : Int},
    DeflateSlow.LoopHeadReachable
        (DeflateSlow.entered caller statePtr flush) statePtr
        (DeflateSlowCodec.stream caller statePtr) flush current →
      current.vars "running" ≠ 1 →
      last = (if flush = Constants.Z_FINISH then 1 else 0) →
      (flush ≠ Constants.Z_FINISH →
        PutByte.cell (DeflateSlow.tailInserted current statePtr)
          (statePtr + DeflateState.symNext) ≠ 0) →
      DeflateHuff.FlushTrace (DeflateSlow.tailInserted current statePtr) after
          statePtr (DeflateSlowCodec.stream caller statePtr) last →
        DeflateSlow.FlushOutputCredit
            (DeflateSlow.tailInserted current statePtr) after statePtr
            (DeflateSlowCodec.stream caller statePtr) 0 ∧
          DeflateStored.backlogLength after statePtr = 0 ∧
          DeflateSlow.ProducerState after (DeflateSlowCodec.stream caller statePtr)
            (if DeflateSlow.finalFlag last then .sealed else .open)

structure RoundTripObservation (before after : Globals)
    (statePtr result : Int) : Prop where
  defaultConfigAfter : DeflateSlow.RoundTripDefaultConfig after statePtr
  outputBase :
    let strm := DeflateSlowCodec.stream before statePtr
    DeflateSlow.outputBase after strm = DeflateSlow.outputBase before strm
  outputBalance :
    let strm := DeflateSlowCodec.stream before statePtr
    PutByte.cell after (strm + ZStream.totalOut) +
        PutByte.cell after (strm + ZStream.availOut) =
      PutByte.cell before (strm + ZStream.totalOut) +
        PutByte.cell before (strm + ZStream.availOut)
  outputReadyAfter :
    let strm := DeflateSlowCodec.stream before statePtr
    FillWindow.OutputSliceReady after statePtr strm
  finishInputEmpty :
    (result = DeflateState.finishStarted ∨
      result = DeflateState.finishDone) →
      let strm := DeflateSlowCodec.stream before statePtr
      PutByte.cell after (strm + ZStream.availIn) = 0
  window15Preserved :
    let strm := DeflateSlowCodec.stream before statePtr
    IntermediateSpecs.Inflate.Window15Encoded
        (region before (DeflateSlow.outputBase before strm)
          (PutByte.cell before (strm + ZStream.totalOut))) →
      IntermediateSpecs.Inflate.Window15Encoded
        (region after (DeflateSlow.outputBase after strm)
          (PutByte.cell after (strm + ZStream.totalOut)))

abbrev CodecProgress := DeflateSlow.StrategyCodecProgress
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The four valid internal block states from which the public `deflate`
driver can eventually return `Z_OK`. -/
def ReturnsToCompressionLoop (result : Int) : Prop :=
  result = DeflateState.needMore ∨ result = DeflateState.finishStarted ∨
    result = DeflateState.blockDone ∨ result = DeflateState.finishDone

/-- Results for which the public driver performs a pending-output copy after
the strategy returns. -/
def ReturnsToDriverFlush (result : Int) : Prop :=
  result = DeflateState.blockDone ∨ result = DeflateState.finishDone

abbrev BackendDiscriminator := Globals → Int → Prop

def SlowDiscriminator : BackendDiscriminator := fun state statePtr =>
  PutByte.cell state (statePtr + DeflateState.level) ≠ 0 ∧
    PutByte.cell state (statePtr + DeflateState.strategy) ≠ Constants.Z_HUFFMAN_ONLY ∧
    PutByte.cell state (statePtr + DeflateState.strategy) ≠ Constants.Z_RLE ∧
    BV.relation 32 .ule
      (PutByte.cell state (statePtr + DeflateState.level)) 3 = false
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Facts produced by one concrete strategy execution and consumed by the
public driver's continuation.  It is not a generic consequence of the canonical strategy
postcondition. -/
def StrategyBoundaryProduced (result : Int) (final : Globals)
    (statePtr flush : Int) : Prop :=
  (IntermediateSpecs.DeflateSlow.ReturnsToCompressionLoop result →
    DriverPendingUInt32 final statePtr) ∧
  (IntermediateSpecs.DeflateSlow.ReturnsToCompressionLoop result →
    flush = Constants.Z_FINISH →
      PutByte.cell final (statePtr + DeflateState.level) ≠ 0 →
      PutByte.cell final (statePtr + DeflateState.symNext) = 0)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
attribute [local irreducible] LongestMatch.searchResult

/-- Public source view of a lazy-choice return.  The three constructors retain
the exact tally result and optional flush selected by the implementation. -/
inductive LazyExitTrace (before : Globals) (statePtr strm : Int) :
    Int → Globals → Prop where
  | previous {emitted final}
      (selected : DeflateSlow.previousGuard before statePtr = true)
      (post : DeflateSlow.PreviousMatchPost before statePtr emitted)
      (full : emitted.vars "block_full" ≠ 0)
      (trace : DeflateHuff.FlushTrace emitted final statePtr strm 0)
      (outputEmpty : PutByte.cell final (strm + ZStream.availOut) = 0) :
      LazyExitTrace before statePtr strm DeflateState.needMore final
  | pendingDirect
      (rejected : DeflateSlow.previousGuard before statePtr = false)
      (available : PutByte.cell before (statePtr + DeflateState.matchAvailable) ≠ 0)
      (notFull :
        (DeflateSlow.pendingTallied before statePtr).vars "block_full" = 0)
      (outputEmpty : PutByte.cell
        (DeflateSlow.pendingAdvanced
          (DeflateSlow.pendingTallied before statePtr) statePtr)
        (strm + ZStream.availOut) = 0) :
      LazyExitTrace before statePtr strm DeflateState.needMore
        (DeflateSlow.pendingAdvanced
          (DeflateSlow.pendingTallied before statePtr) statePtr)
  | pendingFlush {flushed}
      (rejected : DeflateSlow.previousGuard before statePtr = false)
      (available : PutByte.cell before (statePtr + DeflateState.matchAvailable) ≠ 0)
      (full :
        (DeflateSlow.pendingTallied before statePtr).vars "block_full" ≠ 0)
      (trace : DeflateHuff.FlushTrace
        (DeflateSlow.pendingTallied before statePtr) flushed statePtr strm 0)
      (outputEmpty : PutByte.cell (DeflateSlow.pendingAdvanced flushed statePtr)
        (strm + ZStream.availOut) = 0) :
      LazyExitTrace before statePtr strm DeflateState.needMore
        (DeflateSlow.pendingAdvanced flushed statePtr)

/-- Public, codec-neutral projection of a terminating `deflate_slow` body.

Tail
exits start at `tailInserted`, which definitionally includes the possible final
pending-literal tally before the insert bookkeeping and block flush. -/
inductive SourceExitTrace (before : Globals) (statePtr strm flush : Int) :
    Int → Globals → Prop where
  | fillNeedMore {current filled}
      (reachable : DeflateSlow.LoopHeadReachable before statePtr strm flush
        current)
      (filledPost : FillWindow.Post current filled statePtr)
      (running : current.vars "running" = 1)
      (small : BV.relation 32 .ult
        (PutByte.cell current (statePtr + DeflateState.lookahead)) 262 = true)
      (early : BV.relation 32 .ult
          (PutByte.cell filled (statePtr + DeflateState.lookahead)) 262 = true ∧
        flush = Constants.Z_NO_FLUSH) :
      SourceExitTrace before statePtr strm flush DeflateState.needMore filled
  | directLazy {current found final}
      (reachable : DeflateSlow.LoopHeadReachable before statePtr strm flush
        current)
      (foundPost : DeflateSlow.FindCurrentPost current statePtr found)
      (lazy : LazyExitTrace found statePtr strm DeflateState.needMore final)
      (running : current.vars "running" = 1)
      (large : BV.relation 32 .ult
        (PutByte.cell current (statePtr + DeflateState.lookahead)) 262 = false) :
      SourceExitTrace before statePtr strm flush DeflateState.needMore final

  | afterFillLazy {current filled found final}
      (reachable : DeflateSlow.LoopHeadReachable before statePtr strm flush
        current)
      (filledPost : FillWindow.Post current filled statePtr)
      (foundPost : DeflateSlow.FindCurrentPost filled statePtr found)
      (lazy : LazyExitTrace found statePtr strm DeflateState.needMore final)
      (running : current.vars "running" = 1)
      (small : BV.relation 32 .ult
        (PutByte.cell current (statePtr + DeflateState.lookahead)) 262 = true)
      (notEarly : ¬ (BV.relation 32 .ult
          (PutByte.cell filled (statePtr + DeflateState.lookahead)) 262 = true ∧
        flush = Constants.Z_NO_FLUSH))
      (nonempty : PutByte.cell filled (statePtr + DeflateState.lookahead) ≠ 0) :
      SourceExitTrace before statePtr strm flush DeflateState.needMore final
  | finishStarted {current final}
      (reachable : DeflateSlow.LoopHeadReachable before statePtr strm flush
        current)
      (stopped : current.vars "running" ≠ 1)
      (flushEq : flush = Constants.Z_FINISH)
      (sites : DeflateSlow.TailSitesReady current statePtr strm flush)
      (trace : DeflateHuff.FlushTrace
        (DeflateSlow.tailInserted current statePtr) final statePtr strm 1) :
      SourceExitTrace before statePtr strm flush DeflateState.finishStarted final
  | finishDone {current final}
      (reachable : DeflateSlow.LoopHeadReachable before statePtr strm flush
        current)
      (stopped : current.vars "running" ≠ 1)
      (flushEq : flush = Constants.Z_FINISH)
      (sites : DeflateSlow.TailSitesReady current statePtr strm flush)
      (trace : DeflateHuff.FlushTrace
        (DeflateSlow.tailInserted current statePtr) final statePtr strm 1) :
      SourceExitTrace before statePtr strm flush DeflateState.finishDone final
  | blockDoneEmpty {current}
      (reachable : DeflateSlow.LoopHeadReachable before statePtr strm flush
        current)
      (stopped : current.vars "running" ≠ 1)
      (flushNe : flush ≠ Constants.Z_FINISH)
      (sites : DeflateSlow.TailSitesReady current statePtr strm flush)
      (symbols : PutByte.cell (DeflateSlow.tailInserted current statePtr)
        (statePtr + DeflateState.symNext) = 0) :
      SourceExitTrace before statePtr strm flush DeflateState.blockDone
        (DeflateSlow.tailInserted current statePtr)
  | blockDoneFlush {current final}
      (reachable : DeflateSlow.LoopHeadReachable before statePtr strm flush
        current)
      (stopped : current.vars "running" ≠ 1)
      (flushNe : flush ≠ Constants.Z_FINISH)
      (sites : DeflateSlow.TailSitesReady current statePtr strm flush)
      (trace : DeflateHuff.FlushTrace
        (DeflateSlow.tailInserted current statePtr) final statePtr strm 0)
      (symbols : PutByte.cell (DeflateSlow.tailInserted current statePtr)
        (statePtr + DeflateState.symNext) ≠ 0) :
      SourceExitTrace before statePtr strm flush DeflateState.blockDone final
  | tailNeedMore {current final}
      (reachable : DeflateSlow.LoopHeadReachable before statePtr strm flush
        current)
      (stopped : current.vars "running" ≠ 1)
      (flushNe : flush ≠ Constants.Z_FINISH)
      (sites : DeflateSlow.TailSitesReady current statePtr strm flush)
      (trace : DeflateHuff.FlushTrace
        (DeflateSlow.tailInserted current statePtr) final statePtr strm 0)
      (symbols : PutByte.cell (DeflateSlow.tailInserted current statePtr)
        (statePtr + DeflateState.symNext) ≠ 0) :
      SourceExitTrace before statePtr strm flush DeflateState.needMore final
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- These are all ordinary state facts, not a
semantic postcondition about the block being emitted. -/
structure CodecBitstreamLayout (state : Globals) (statePtr strm : Int) : Prop where
  streamEq : IntermediateSpecs.DeflateSlow.TrFlushBlockCodec.stream state statePtr = strm
  stateLink : PutByte.cell state (strm + ZStream.state) = statePtr
  headerPresent : 2 ≤ (IntermediateSpecs.DeflateSlow.publicOutput state strm).length
  /-- The already-published prefix is a real caller-owned memory slice. -/
  publicValid : RegionValid state (IntermediateSpecs.DeflateSlow.outputBase state strm)
    (PutByte.cell state (strm + ZStream.totalOut))
  /-- The published prefix lies before the stream/state/backend allocations,
  so candidate-tree construction cannot overwrite it. -/
  publicBeforeStream : IntermediateSpecs.DeflateSlow.outputBase state strm +
    PutByte.cell state (strm + ZStream.totalOut) ≤ strm
  pendingOutEq : PutByte.cell state (statePtr + DeflateState.pendingOut) =
    PutByte.cell state (statePtr + DeflateState.pendingBuf)
  bufferNonnegative : 0 ≤ PutByte.cell state (statePtr + DeflateState.biBuf)
  bufferBelow : PutByte.cell state (statePtr + DeflateState.biBuf) < 65536
  validNonnegative : 0 ≤ PutByte.cell state (statePtr + DeflateState.biValid)
  validBelow : PutByte.cell state (statePtr + DeflateState.biValid) < 4294967296
  /-- Bits above the live cursor are zero.  An arbitrary 16-bit value is not
  sufficient, since the implementation combines new bits with `bi_buf` by
  bitwise OR. -/
  bufferCanonical : IntermediateSpecs.DeflateSlow.PendingBitBufferCanonical
    state statePtr
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
structure OpenStrategyAt (state : Globals) (statePtr strm : Int) : Prop where
  strategy : Nonempty
    (IntermediateSpecs.DeflateSlow.StrategyHistory state statePtr)
  streamEq : IntermediateSpecs.DeflateSlow.TrFlushBlockCodec.stream state statePtr = strm
  cursor : IntermediateSpecs.DeflateSlow.CodecCursorAt state state statePtr strm
    (IntermediateSpecs.DeflateSlow.codecBits state statePtr).length
  bitBufferCanonical : IntermediateSpecs.DeflateSlow.PendingBitBufferCanonical
    state statePtr
  /-- The public `compress2` configuration fixes `memLevel = 8`, hence the
  concrete strategy symbol capacity is 16384.  Stored selection needs this
  exact operational bound to justify its 16-bit LEN field. -/
  litBufsizeValue : PutByte.cell state (statePtr + DeflateState.litBufsize) = 16384
  resume : IntermediateSpecs.DeflateStored.ResumeLayout state statePtr
  /-- Physical sibling of the semantic producer history.  Retaining it at
  every open strategy point lets the concrete block emitters splice their
  pending-bit trace into the cumulative public stream without postulating a
  branch-specific codec result. -/
  layout : IntermediateSpecs.DeflateSlow.CodecBitstreamLayout state statePtr strm
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The caller-owned input/output allocation from which the four cumulative
observations follow.  It does not quantify over, or predict, a completed strategy execution. -/
structure ObservationReady (state : Globals) (strm : Int) where
  origin : Globals
  source : Int
  sourceLength : Int
  destination : Int
  capacity : Int
  inputRemaining : Int
  outputRemaining : Int
  view : IntermediateSpecs.DeflateSlow.BufferView origin state strm source sourceLength
    destination capacity inputRemaining outputRemaining
  inputTotalNonnegative :
    0 ≤ PutByte.cell state (strm + ZStream.totalIn)

abbrev SlowReach (state : Globals) (statePtr flush : Int) (current : Globals) :
    Prop :=
  IntermediateSpecs.DeflateSlow.LoopHeadReachable
    (DeflateSlow.deflateSlow.enter state [statePtr, flush]) statePtr
    (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) flush current

/-- Satisfiable, site-indexed semantic readiness of the lazy parser. -/
structure SlowLocalCodecReadyV2 (state : Globals) (statePtr flush : Int) :
    Prop where
  observations : Nonempty (ObservationReady state
    (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr))
  /-- The history does not mention `strstart`). -/
  headOpen : ∀ {current},
    SlowReach state statePtr flush current →
    IntermediateSpecs.DeflateSlow.ProducerState current
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) .open
  filledOpen : ∀ {current filled},
    SlowReach state statePtr flush current →
    IntermediateSpecs.FillWindow.Post current filled statePtr →
    IntermediateSpecs.DeflateSlow.ProducerState filled
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) .open
  previousSite : ∀ {current found emitted},
    SlowReach state statePtr flush current →
    IntermediateSpecs.DeflateSlow.FoundStep statePtr flush current found →
    IntermediateSpecs.DeflateSlow.previousGuard found statePtr = true →
    IntermediateSpecs.DeflateSlow.PreviousMatchPost found statePtr emitted →
    IntermediateSpecs.DeflateSlow.OpenStrategyAt emitted statePtr
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr)
  previousFlushOpen : ∀ {current found emitted after},
    SlowReach state statePtr flush current →
    IntermediateSpecs.DeflateSlow.FoundStep statePtr flush current found →
    IntermediateSpecs.DeflateSlow.previousGuard found statePtr = true →
    IntermediateSpecs.DeflateSlow.PreviousMatchPost found statePtr emitted →
    emitted.vars "block_full" ≠ 0 →
    IntermediateSpecs.DeflateHuff.FlushTrace emitted after statePtr
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) 0 →
    IntermediateSpecs.DeflateSlow.ProducerState after
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) .open
  /-- Tallying the pending literal at `strstart - 1` closes the one-byte gap
  left by the delay step. -/
  pendingSite : ∀ {current found},
    SlowReach state statePtr flush current →
    IntermediateSpecs.DeflateSlow.FoundStep statePtr flush current found →
    IntermediateSpecs.DeflateSlow.previousGuard found statePtr = false →
    PutByte.cell found (statePtr + DeflateState.matchAvailable) ≠ 0 →
    IntermediateSpecs.DeflateSlow.OpenStrategyAt
      (IntermediateSpecs.DeflateSlow.pendingTallied found statePtr) statePtr
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr)
  pendingFlushOpen : ∀ {current found after},
    SlowReach state statePtr flush current →
    IntermediateSpecs.DeflateSlow.FoundStep statePtr flush current found →
    IntermediateSpecs.DeflateSlow.previousGuard found statePtr = false →
    PutByte.cell found (statePtr + DeflateState.matchAvailable) ≠ 0 →
    (IntermediateSpecs.DeflateSlow.pendingTallied found statePtr).vars
      "block_full" ≠ 0 →
    IntermediateSpecs.DeflateHuff.FlushTrace
      (IntermediateSpecs.DeflateSlow.pendingTallied found statePtr) after statePtr
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) 0 →
    IntermediateSpecs.DeflateSlow.ProducerState after
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) .open
  /-- Advancing past the pending literal, with or without the intermediate
  flush, changes neither the emitted blocks nor the consumed input. -/
  pendingAdvancedOpen : ∀ {current found after},
    SlowReach state statePtr flush current →
    IntermediateSpecs.DeflateSlow.FoundStep statePtr flush current found →
    IntermediateSpecs.DeflateSlow.previousGuard found statePtr = false →
    PutByte.cell found (statePtr + DeflateState.matchAvailable) ≠ 0 →
    (after = IntermediateSpecs.DeflateSlow.pendingTallied found statePtr ∨
      (IntermediateSpecs.DeflateSlow.pendingTallied found statePtr).vars
          "block_full" ≠ 0 ∧
        IntermediateSpecs.DeflateHuff.FlushTrace
          (IntermediateSpecs.DeflateSlow.pendingTallied found statePtr) after
          statePtr (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) 0) →
    IntermediateSpecs.DeflateSlow.ProducerState
      (IntermediateSpecs.DeflateSlow.pendingAdvanced after statePtr)
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) .open
  /-- The tail tallies any pending literal first, so the stopped head's
  inserted state is an exact open strategy point. -/
  tailSite : ∀ {current},
    SlowReach state statePtr flush current →
    current.vars "running" ≠ 1 →
    IntermediateSpecs.DeflateSlow.OpenStrategyAt
      (IntermediateSpecs.DeflateSlow.tailInserted current statePtr) statePtr
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr)
  tailFlushOpen : ∀ {current after},
    SlowReach state statePtr flush current →
    current.vars "running" ≠ 1 →
    flush ≠ Constants.Z_FINISH →
    PutByte.cell (IntermediateSpecs.DeflateSlow.tailInserted current statePtr)
      (statePtr + DeflateState.symNext) ≠ 0 →
    IntermediateSpecs.DeflateHuff.FlushTrace
      (IntermediateSpecs.DeflateSlow.tailInserted current statePtr) after statePtr
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) 0 →
    IntermediateSpecs.DeflateSlow.ProducerState after
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) .open
  tailSealed : ∀ {current after},
    SlowReach state statePtr flush current →
    current.vars "running" ≠ 1 →
    flush = Constants.Z_FINISH →
    IntermediateSpecs.DeflateHuff.FlushTrace
      (IntermediateSpecs.DeflateSlow.tailInserted current statePtr) after statePtr
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) 1 →
    IntermediateSpecs.DeflateSlow.ProducerState after
      (IntermediateSpecs.DeflateSlow.DeflateSlowCodec.stream state statePtr) .sealed

/-- Concrete slow codec-ready predicate: the satisfiable site-indexed record. -/
def slowCodecReady : IntermediateSpecs.DeflateSlow.CodecReady :=
  fun state statePtr flush => SlowLocalCodecReadyV2 state statePtr flush
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Legal monotone movement of the producer phase. -/
inductive _root_.LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.ProducerPhase.Advances : DeflateSlow.ProducerPhase → DeflateSlow.ProducerPhase → Prop where
  | open_open : DeflateSlow.ProducerPhase.Advances .open .open
  | open_sealed : DeflateSlow.ProducerPhase.Advances .open .sealed
  | open_done : DeflateSlow.ProducerPhase.Advances .open .done
  | sealed_sealed : DeflateSlow.ProducerPhase.Advances .sealed .sealed
  | sealed_done : DeflateSlow.ProducerPhase.Advances .sealed .done
  | done_done : DeflateSlow.ProducerPhase.Advances .done .done
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end
