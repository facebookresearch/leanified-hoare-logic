-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BuildTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.CompressDynamicBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.CompressFixedBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.ReadBuf
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.ReadBuf
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.SlideHash
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.StaticLiteralBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.Zmemcpy
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.Zmemzero

/-!
# `fill_window`: definitions

The definitions filed under `FillWindow` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/FillWindow.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def MemoryFrame (before after : Globals) : Prop :=
  before.vars = after.vars ∧
    (∀ name, name ≠ "mem" → after.arrs name = before.arrs name) ∧
    (memory after).length = (memory before).length

def UInt32 (value : Int) : Prop :=
  0 ≤ value ∧ value < 4294967296

def UInt64 (value : Int) : Prop :=
  0 ≤ value ∧ value < 18446744073709551616

def field (state : Globals) (statePtr offset : Int) : Int :=
  PutByte.cell state (statePtr + offset)

def stream (state : Globals) (statePtr : Int) : Int :=
  field state statePtr DeflateState.strm

def available (state : Globals) (statePtr : Int) : Int :=
  BV.norm 32 (PutByte.cell state (stream state statePtr + ZStream.availIn))

/-- Exact memory footprint of `fill_window`, including the transitive writes
performed by `read_buf`, `slide_hash`, `zmemcpy`, and `zmemzero`.  The base
pointers and region sizes named here are stable throughout the function. -/
def MayWrite (before : Globals) (statePtr address : Int) : Prop :=
  address = statePtr + DeflateState.matchStart ∨
    address = statePtr + DeflateState.strstart ∨
    address = statePtr + DeflateState.blockStart ∨
    address = statePtr + DeflateState.insert ∨
    address = statePtr + DeflateState.insH ∨
    address = statePtr + DeflateState.lookahead ∨
    address = statePtr + DeflateState.highWater ∨
    address = stream before statePtr + ZStream.availIn ∨
    address = stream before statePtr + ZStream.adler ∨
    address = stream before statePtr + ZStream.nextIn ∨
    address = stream before statePtr + ZStream.totalIn ∨
    (PutByte.cell before (statePtr + DeflateState.window) ≤ address ∧
      address < PutByte.cell before (statePtr + DeflateState.window) +
        PutByte.cell before (statePtr + DeflateState.windowSize)) ∨
    (PutByte.cell before (statePtr + DeflateState.head) ≤ address ∧
      address < PutByte.cell before (statePtr + DeflateState.head) +
        PutByte.cell before (statePtr + DeflateState.hashSize)) ∨
    (PutByte.cell before (statePtr + DeflateState.prev) ≤ address ∧
      address < PutByte.cell before (statePtr + DeflateState.prev) +
        PutByte.cell before (statePtr + DeflateState.wSize))

/-- Memory outside the concrete `fill_window` footprint is observationally
unchanged.  `MemoryFrame` also records preservation of non-memory arrays and
of the memory length. -/
def UnchangedOutside (before after : Globals) (mayWrite : Int → Prop) : Prop :=
  MemoryFrame before after ∧
    ∀ address, 0 ≤ address → address.toNat < (memory before).length →
      ¬mayWrite address → PutByte.cell after address = PutByte.cell before address

def windowFree (state : Globals) (statePtr : Int) : Int :=
  BV.norm 32
    (field state statePtr DeflateState.windowSize -
      field state statePtr DeflateState.lookahead -
      field state statePtr DeflateState.strstart)

def slideNeeded (state : Globals) (statePtr : Int) : Bool :=
  BV.relation 32 .ule
    (BV.binaryTotal 32 .add
      (field state statePtr DeflateState.wSize)
      (BV.binaryTotal 32 .sub
        (field state statePtr DeflateState.wSize) 262))
    (field state statePtr DeflateState.strstart)

/-- In particular,
the metadata, byte window, hash tables, and unread input cannot overwrite one
another through a callee. -/
def CoreReady (state : Globals) (statePtr : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧
    let strm := stream state statePtr
    let window := field state statePtr DeflateState.window
    let windowSize := field state statePtr DeflateState.windowSize
    let wsize := field state statePtr DeflateState.wSize
    let head := field state statePtr DeflateState.head
    let hashSize := field state statePtr DeflateState.hashSize
    let previous := field state statePtr DeflateState.prev
    let input := PutByte.cell state (strm + ZStream.nextIn)
    let inputSize := available state statePtr
    RegionValid state strm ZStream.size ∧
      RegionValid state window windowSize ∧
      window ≠ 0 ∧
      RegionValid state head hashSize ∧
      RegionValid state previous wsize ∧
      RegionValid state input inputSize ∧
      ByteString (region state input inputSize) ∧
      PairwiseDisjoint
        [(statePtr, DeflateState.size), (strm, ZStream.size),
          (window, windowSize), (head, hashSize), (previous, wsize),
          (input, inputSize)] ∧
      PutByte.cell state (strm + ZStream.state) = statePtr ∧
      (field state statePtr DeflateState.wrap = 1 →
        (ReadBuf.decodedSums
          (PutByte.cell state (strm + ZStream.adler))).1 < 65521 ∧
        (ReadBuf.decodedSums
          (PutByte.cell state (strm + ZStream.adler))).2 < 65521) ∧
      UInt32 (PutByte.cell state (strm + ZStream.availIn)) ∧
      UInt64 (PutByte.cell state (strm + ZStream.totalIn)) ∧
      PutByte.cell state (strm + ZStream.totalIn) + inputSize <
        18446744073709551616 ∧
      262 ≤ wsize ∧ wsize ≤ 32768 ∧ UInt32 wsize ∧
      windowSize = 2 * wsize ∧
      UInt64 windowSize ∧ UInt32 hashSize ∧
      UInt32 (field state statePtr DeflateState.wMask) ∧
      field state statePtr DeflateState.wMask < wsize ∧
      UInt32 (field state statePtr DeflateState.hashMask) ∧
      field state statePtr DeflateState.hashMask < hashSize ∧
      UInt32 (field state statePtr DeflateState.hashShift) ∧
      UInt32 (field state statePtr DeflateState.strstart) ∧
      UInt32 (field state statePtr DeflateState.lookahead) ∧
      UInt32 (field state statePtr DeflateState.insert) ∧
      field state statePtr DeflateState.insert ≤
        field state statePtr DeflateState.strstart ∧
      field state statePtr DeflateState.strstart +
          field state statePtr DeflateState.lookahead ≤ windowSize ∧
      UInt64 (field state statePtr DeflateState.highWater) ∧
      field state statePtr DeflateState.highWater ≤ windowSize

/-- `cutoff` is the
first string position not yet inserted into the tables.  Every head points
strictly before it, and every nonzero predecessor still in the circular
`prev` window points strictly backwards.
This is a property of the current arrays only; it contains no execution or
callee-post closure. -/
def HashChainInvariant (state : Globals) (statePtr : Int) : Prop :=
  let strstart := field state statePtr DeflateState.strstart
  let insert := field state statePtr DeflateState.insert
  let cutoff := strstart - insert
  let head := field state statePtr DeflateState.head
  let hashSize := field state statePtr DeflateState.hashSize
  let previous := field state statePtr DeflateState.prev
  let wsize := field state statePtr DeflateState.wSize
  let wMask := field state statePtr DeflateState.wMask
  0 ≤ cutoff ∧
    (∀ slot, 0 ≤ slot → slot < hashSize →
      let value := BV.norm 16 (PutByte.cell state (head + slot))
      value = 0 ∨ value < cutoff) ∧
    (∀ current, 0 < current → cutoff - wsize < current →
      current < cutoff →
      let index := BV.binaryTotal 32 .and current wMask
      let value := BV.norm 16 (PutByte.cell state (previous + index))
      value = 0 ∨ value < current)

/-- Nodes reachable by following the hash heads and circular predecessor
links.  -/
inductive HashReachable (mem : List Int)
    (head hashSize previous wmask : Int) : Int → Prop where
  | head (slot : Int) (nonnegative : 0 ≤ slot) (below : slot < hashSize) :
      HashReachable mem head hashSize previous wmask
        (BV.norm 16 (mem.getD (head + slot).toNat 0))
  | previous {current : Int}
      (reachable : HashReachable mem head hashSize previous wmask current)
      (nonzero : current ≠ 0) :
      HashReachable mem head hashSize previous wmask
        (BV.norm 16
          (mem.getD
            (previous + BV.binaryTotal 32 .and current wmask).toNat 0))

/-- Every nonzero hash node reachable in the current tables lies below an
explicit logical cutoff.  The explicit form is useful while a strategy has
inserted a string but has not yet advanced `strstart`. -/
def ReachableHashBound (state : Globals) (statePtr cutoff : Int) : Prop :=
  let head := field state statePtr DeflateState.head
  let hashSize := field state statePtr DeflateState.hashSize
  let previous := field state statePtr DeflateState.prev
  let wmask := field state statePtr DeflateState.wMask
  ∀ current,
    HashReachable (memory state) head hashSize previous wmask current →
      current = 0 ∨ (0 < current ∧ current < cutoff)

/-- Exactly the hash nodes reachable by `longest_match` are valid positions
strictly before the first string not yet inserted.  This survives deliberate
strategy skips because their stale `prev` slots are unreachable. -/
def ReachableHashBeforeCutoff (state : Globals) (statePtr : Int) : Prop :=
  let cutoff := field state statePtr DeflateState.strstart -
    field state statePtr DeflateState.insert
  0 ≤ cutoff ∧ ReachableHashBound state statePtr cutoff

/-- Frontier of strings that can already have been inserted into a hash
chain.  Two trailing lookahead bytes are not hashable; -/
def hashLookaheadFrontier (state : Globals) (statePtr : Int) : Int :=
  max 0
    (field state statePtr DeflateState.strstart +
      field state statePtr DeflateState.lookahead - 2)

/-- Every reachable hash node lies before the end-of-input frontier.  Unlike
`ReachableHashBeforeCutoff`, this remains strong enough when a strategy tail
sets `insert` to `min strstart 2`. -/
def ReachableHashBeforeFrontier (state : Globals) (statePtr : Int) : Prop :=
  ReachableHashBound state statePtr (hashLookaheadFrontier state statePtr)

/-- The latter describes the tables, while this fact is what
makes circular `prev` indices stable when a window is slid by `wSize`. -/
def Window15Geometry (state : Globals) (statePtr : Int) : Prop :=
  field state statePtr DeflateState.wSize = 32768 ∧
    field state statePtr DeflateState.wMask = 32767

def afterSlideFields (state : Globals) (statePtr : Int) : Globals :=
  let wsize := field state statePtr DeflateState.wSize
  let matched := PutByte.setCell state (statePtr + DeflateState.matchStart)
    (BV.binaryTotal 32 .sub
      (field state statePtr DeflateState.matchStart) wsize)
  let started := PutByte.setCell matched (statePtr + DeflateState.strstart)
    (BV.binaryTotal 32 .sub
      (field matched statePtr DeflateState.strstart)
      (field matched statePtr DeflateState.wSize))
  let blocked := PutByte.setCell started (statePtr + DeflateState.blockStart)
    (field started statePtr DeflateState.blockStart -
      field started statePtr DeflateState.wSize)
  if BV.relation 32 .ult
      (field blocked statePtr DeflateState.strstart)
      (field blocked statePtr DeflateState.insert) then
    PutByte.setCell blocked (statePtr + DeflateState.insert)
      (field blocked statePtr DeflateState.strstart)
  else blocked

/-- Relational output of the optional `zmemcpy`/`slide_hash` phase. -/
def SlidePost (before after : Globals) (statePtr moreBefore moreAfter : Int)
    (didSlide : Bool) : Prop :=
  if slideNeeded before statePtr then
    didSlide = true ∧
      let window := field before statePtr DeflateState.window
      let wsize := field before statePtr DeflateState.wSize
      let length := BV.binaryTotal 32 .sub wsize moreBefore
      ∃ copied,
        Zmemcpy.exactSpec.post [window, window + wsize, length] before copied ∧
          let adjusted := afterSlideFields copied statePtr
          SlideHash.exactSpec.post [statePtr] adjusted after ∧
            moreAfter = BV.binaryTotal 32 .add moreBefore
              (field adjusted statePtr DeflateState.wSize)
  else
    didSlide = false ∧ after = before ∧ moreAfter = moreBefore

def hashStep (state : Globals) (statePtr stringIndex : Int) : Globals :=
  let window := field state statePtr DeflateState.window
  let nextByte := BV.norm 8 (PutByte.cell state (window + stringIndex + 2))
  let shifted := BV.binaryTotal 32 .shl
    (field state statePtr DeflateState.insH)
    (field state statePtr DeflateState.hashShift)
  let hash := BV.binaryTotal 32 .and
    (BV.binaryTotal 32 .xor shifted nextByte)
    (field state statePtr DeflateState.hashMask)
  let withHash := PutByte.setCell state (statePtr + DeflateState.insH) hash
  let previousAddress := field withHash statePtr DeflateState.prev +
    BV.binaryTotal 32 .and stringIndex
      (field withHash statePtr DeflateState.wMask)
  let headAddress := field withHash statePtr DeflateState.head +
    field withHash statePtr DeflateState.insH
  let withPrevious := PutByte.setCell withHash previousAddress
    (BV.norm 16 (PutByte.cell withHash headAddress))
  let withHead := PutByte.setCell withPrevious
    (field withPrevious statePtr DeflateState.head +
      field withPrevious statePtr DeflateState.insH)
    (BV.norm 16 stringIndex)
  PutByte.setCell withHead (statePtr + DeflateState.insert)
    (BV.binaryTotal 32 .sub
      (field withHead statePtr DeflateState.insert) 1)

def hashLoopEffect (statePtr : Int) : Nat → Int → Globals → Globals
  | 0, _, state => state
  | fuel + 1, stringIndex, state =>
      if field state statePtr DeflateState.insert = 0 then state
      else
        let stepped := hashStep state statePtr stringIndex
        if BV.relation 32 .ult
            (BV.binaryTotal 32 .add
              (field stepped statePtr DeflateState.lookahead)
              (field stepped statePtr DeflateState.insert)) 3 then
          stepped
        else
          hashLoopEffect statePtr fuel
            (BV.binaryTotal 32 .add stringIndex 1) stepped

def initializeHashEffect (state : Globals) (statePtr : Int) : Globals :=
  if BV.relation 32 .ule 3
      (BV.binaryTotal 32 .add
        (field state statePtr DeflateState.lookahead)
        (field state statePtr DeflateState.insert)) then
    let stringIndex := BV.binaryTotal 32 .sub
      (field state statePtr DeflateState.strstart)
      (field state statePtr DeflateState.insert)
    let window := field state statePtr DeflateState.window
    let seeded := PutByte.setCell state (statePtr + DeflateState.insH)
      (BV.norm 32 (PutByte.cell state (window + stringIndex)))
    let shifted := BV.binaryTotal 32 .shl
      (field seeded statePtr DeflateState.insH)
      (field seeded statePtr DeflateState.hashShift)
    let mixed := PutByte.setCell seeded (statePtr + DeflateState.insH)
      (BV.binaryTotal 32 .and
        (BV.binaryTotal 32 .xor shifted
          (BV.norm 8 (PutByte.cell seeded (window + stringIndex + 1))))
        (field seeded statePtr DeflateState.hashMask))
    hashLoopEffect statePtr
      (BV.norm 32 (field mixed statePtr DeflateState.insert)).toNat
      stringIndex mixed
  else state

/-- `continues` is the value retained in the local `filling` flag. -/
def FillInputPost (before after : Globals) (statePtr more consumed : Int)
    (continues : Bool) : Prop :=
  let strm := stream before statePtr
  if PutByte.cell before (strm + ZStream.availIn) = 0 then
    consumed = 0 ∧ continues = false ∧ after = before
  else
    let destination := field before statePtr DeflateState.window +
      field before statePtr DeflateState.strstart +
      field before statePtr DeflateState.lookahead
    ∃ readState,
      ReadBuf.exactSpec.post [strm, destination, more] before consumed readState ∧
        let grown := PutByte.setCell readState (statePtr + DeflateState.lookahead)
          (BV.binaryTotal 32 .add
            (field readState statePtr DeflateState.lookahead) consumed)
        after = initializeHashEffect grown statePtr ∧
          continues =
            !(BV.relation 32 .ult
                (field after statePtr DeflateState.lookahead) 262 = false ||
              PutByte.cell after (strm + ZStream.availIn) = 0)

def LoopStep (before after : Globals) (statePtr consumed : Int)
    (didSlide continues : Bool) : Prop :=
  let more := windowFree before statePtr
  ∃ slid moreAfter,
    SlidePost before slid statePtr more moreAfter didSlide ∧
      FillInputPost slid after statePtr moreAfter consumed continues

inductive LoopTrace (statePtr : Int) (initial : Globals) :
    Globals → Int → Int → Bool → Prop where
  | start : LoopTrace statePtr initial initial 0 0 true
  | step {before after : Globals} {consumed slides readCount : Int}
      {didSlide continues : Bool} :
      LoopTrace statePtr initial before consumed slides true →
      LoopStep before after statePtr readCount didSlide continues →
      LoopTrace statePtr initial after (consumed + readCount)
        (slides + if didSlide then 1 else 0) continues

def zeroHighWaterPost (before after : Globals) (statePtr : Int) : Prop :=
  let highWater := field before statePtr DeflateState.highWater
  let windowSize := field before statePtr DeflateState.windowSize
  if BV.relation 64 .ult highWater windowSize then
    let current := BV.binaryTotal 64 .add
      (field before statePtr DeflateState.strstart)
      (field before statePtr DeflateState.lookahead)
    if BV.relation 64 .ult highWater current then
      let availableCount := BV.binaryTotal 64 .sub windowSize current
      let count := if BV.relation 64 .ult 258 availableCount then
        258 else availableCount
      ∃ zeroed,
        Zmemzero.exactSpec.post
          [field before statePtr DeflateState.window + current, count]
          before zeroed ∧
          after = PutByte.setCell zeroed (statePtr + DeflateState.highWater)
            (BV.binaryTotal 64 .add current count)
    else if BV.relation 64 .ult highWater
        (BV.binaryTotal 64 .add current 258) then
      let wanted := BV.binaryTotal 64 .sub
        (BV.binaryTotal 64 .add current 258) highWater
      let remaining := BV.binaryTotal 64 .sub windowSize highWater
      let count := if BV.relation 64 .ult remaining wanted then
        remaining else wanted
      ∃ zeroed,
        Zmemzero.exactSpec.post
          [field before statePtr DeflateState.window + highWater, count]
          before zeroed ∧
          after = PutByte.setCell zeroed (statePtr + DeflateState.highWater)
            (BV.binaryTotal 64 .add highWater count)
    else after = before
  else after = before

/-- Static, caller-facing precondition.  -/
def Ready (state : Globals) (statePtr : Int) : Prop :=
  CoreReady state statePtr

def ConsumptionSummary (before after : Globals) (statePtr consumed slides : Int) :
    Prop :=
  let strm := stream before statePtr
  let input := PutByte.cell before (strm + ZStream.nextIn)
  let initialAvailable := available before statePtr
  0 ≤ consumed ∧ consumed ≤ initialAvailable ∧ 0 ≤ slides ∧
    PutByte.cell after (strm + ZStream.availIn) =
      BV.binaryTotal 32 .sub initialAvailable consumed ∧
    PutByte.cell after (strm + ZStream.nextIn) = input + consumed ∧
    PutByte.cell after (strm + ZStream.totalIn) = BV.binaryTotal 64 .add
      (PutByte.cell before (strm + ZStream.totalIn)) consumed ∧
    field after statePtr DeflateState.lookahead = BV.binaryTotal 32 .add
      (field before statePtr DeflateState.lookahead) consumed ∧
    field after statePtr DeflateState.strstart =
      field before statePtr DeflateState.strstart -
        slides * field before statePtr DeflateState.wSize ∧
    region after
        (field after statePtr DeflateState.window +
          field after statePtr DeflateState.strstart +
          field after statePtr DeflateState.lookahead - consumed)
        consumed = region before input consumed ∧
    (BV.relation 32 .ult
        (field after statePtr DeflateState.lookahead) 262 = false ∨
      PutByte.cell after (strm + ZStream.availIn) = 0)

/-- Driver fields which strategy implementations never modify. -/
def StrategyFieldsPreserved
    (before after : Globals) (statePtr strm : Int) : Prop :=
  PutByte.cell after (strm + ZStream.zalloc) =
      PutByte.cell before (strm + ZStream.zalloc) ∧
    PutByte.cell after (strm + ZStream.zfree) =
      PutByte.cell before (strm + ZStream.zfree) ∧
    field after statePtr DeflateState.status =
      field before statePtr DeflateState.status

def WindowFieldsPreserved
    (before after : Globals) (statePtr : Int) : Prop :=
  let strm := stream before statePtr
  StrategyFieldsPreserved before after statePtr strm ∧
    stream after statePtr = strm ∧
    PutByte.cell after (strm + ZStream.nextOut) =
      PutByte.cell before (strm + ZStream.nextOut) ∧
    PutByte.cell after (strm + ZStream.availOut) =
      PutByte.cell before (strm + ZStream.availOut) ∧
    PutByte.cell after (strm + ZStream.totalOut) =
      PutByte.cell before (strm + ZStream.totalOut) ∧
    field after statePtr DeflateState.matchesField =
      field before statePtr DeflateState.matchesField ∧
    field after statePtr DeflateState.symNext =
      field before statePtr DeflateState.symNext ∧
    field after statePtr DeflateState.symEnd =
      field before statePtr DeflateState.symEnd ∧
    field after statePtr DeflateState.pendingBuf =
      field before statePtr DeflateState.pendingBuf ∧
    field after statePtr DeflateState.pendingBufSize =
      field before statePtr DeflateState.pendingBufSize ∧
    field after statePtr DeflateState.pending =
      field before statePtr DeflateState.pending ∧
    field after statePtr DeflateState.pendingOut =
      field before statePtr DeflateState.pendingOut ∧
    field after statePtr DeflateState.litBufsize =
      field before statePtr DeflateState.litBufsize ∧
    field after statePtr DeflateState.symBuf =
      field before statePtr DeflateState.symBuf

def Post (before after : Globals) (statePtr : Int) : Prop :=
  MemoryFrame before after ∧ WindowFieldsPreserved before after statePtr ∧
    CoreReady after statePtr ∧
    ∃ loopFinal consumed slides,
      LoopTrace statePtr before loopFinal consumed slides false ∧
        zeroHighWaterPost loopFinal after statePtr ∧
        ConsumptionSummary before after statePtr consumed slides ∧
        (Window15Geometry before statePtr →
          HashChainInvariant before statePtr →
          Window15Geometry after statePtr ∧
            HashChainInvariant after statePtr) ∧
        UnchangedOutside before after (MayWrite before statePtr) ∧
        (Window15Geometry before statePtr →
          ReachableHashBeforeCutoff before statePtr →
          Window15Geometry after statePtr ∧
            ReachableHashBeforeCutoff after statePtr) ∧
        (Window15Geometry before statePtr →
          ReachableHashBeforeFrontier before statePtr →
          Window15Geometry after statePtr ∧
            ReachableHashBeforeFrontier after statePtr)

/-- Persistent allocation ownership, ordering and separation for the stream
and deflate-owned allocations.  A public caller replaces them between calls and reconstructs their
separation from the facts that they lie before `strm`. -/
def StrategyArenaLayout (state : Globals) (statePtr : Int) : Prop :=
  let strm := PutByte.cell state (statePtr + DeflateState.strm)
  let window := PutByte.cell state (statePtr + DeflateState.window)
  let windowSize := PutByte.cell state (statePtr + DeflateState.windowSize)
  let head := PutByte.cell state (statePtr + DeflateState.head)
  let hashSize := PutByte.cell state (statePtr + DeflateState.hashSize)
  let previous := PutByte.cell state (statePtr + DeflateState.prev)
  let wsize := PutByte.cell state (statePtr + DeflateState.wSize)
  let pendingBuf := PutByte.cell state (statePtr + DeflateState.pendingBuf)
  let pendingSize := PutByte.cell state (statePtr + DeflateState.pendingBufSize)
  PairwiseDisjoint
      [(statePtr, DeflateState.size), (strm, ZStream.size),
       (window, windowSize), (head, hashSize), (previous, wsize),
       (pendingBuf, pendingSize)] ∧
    strm + ZStream.size ≤ statePtr ∧
    statePtr + DeflateState.size ≤ window ∧
    window + windowSize ≤ previous ∧
    previous + wsize ≤ head ∧
    head + hashSize ≤ pendingBuf ∧
    GenBitlen.UserRegion state statePtr DeflateState.size ∧
    GenBitlen.UserRegion state strm ZStream.size ∧
    GenBitlen.UserRegion state window windowSize ∧
    GenBitlen.UserRegion state head hashSize ∧
    GenBitlen.UserRegion state previous wsize ∧
    GenBitlen.UserRegion state pendingBuf pendingSize
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def setField (state : Globals) (base offset value : Int) : Globals :=
  PutByte.setCell state (base + offset) value

/-- Unlike the strategy `*Safety` predicates, this package
contains no reachability closure over future executions. -/
def SymbolPrefixBytes (state : Globals) (statePtr : Int) : Prop :=
  ByteString (region state
    (PutByte.cell state (statePtr + DeflateState.symBuf))
    (PutByte.cell state (statePtr + DeflateState.symNext)))

def literalUseCount (state : Globals) (statePtr node : Int) : Nat :=
  ((List.range
      ((PutByte.cell state (statePtr + DeflateState.symNext)).toNat / 3)).filter
    fun ordinal =>
      let index := 3 * Int.ofNat ordinal
      let distance :=
        CompressDynamicBlock.symbolDistance state statePtr index
      let literal :=
        CompressDynamicBlock.symbolLiteral state statePtr index
      (distance = 0 ∧ literal = node) ∨
        (distance ≠ 0 ∧
          BV.binaryTotal 32 .add (LengthCode.value literal) 257 = node)).length

def distanceUseCount (state : Globals) (statePtr node : Int) : Nat :=
  ((List.range
      ((PutByte.cell state (statePtr + DeflateState.symNext)).toNat / 3)).filter
    fun ordinal =>
      let index := 3 * Int.ofNat ordinal
      let distance :=
        CompressDynamicBlock.symbolDistance state statePtr index
      distance ≠ 0 ∧
        DistanceCode.value
          (BV.binaryTotal 32 .sub distance 1) = node).length

/-- Exact correspondence between the recorded three-byte symbols and the two
frequency trees.  The extra literal frequency is the mandatory end-of-block
symbol installed by `init_block`. -/
def SymbolFrequenciesMatch (state : Globals) (statePtr : Int) : Prop :=
  (∀ node, 0 ≤ node → node < 286 →
    BV.norm 16
        (PutByte.cell state
          (GenBitlen.treeAddress
            (statePtr + DeflateState.dynLtree) node 0)) =
      Int.ofNat (literalUseCount state statePtr node) +
        if node = 256 then 1 else 0) ∧
  (∀ node, 0 ≤ node → node < 30 →
    BV.norm 16
        (PutByte.cell state
          (GenBitlen.treeAddress
            (statePtr + DeflateState.dynDtree) node 0)) =
      Int.ofNat (distanceUseCount state statePtr node))

/-- Raw 16-bit frequency cells are canonical in all three dynamic trees.
-/
def HuffmanFrequenciesNormalized (state : Globals) (statePtr : Int) : Prop :=
  GenBitlen.RawFrequenciesNormalized state
      (statePtr + DeflateState.dynLtree) 285 ∧
    GenBitlen.RawFrequenciesNormalized state
      (statePtr + DeflateState.dynDtree) 29 ∧
    GenBitlen.RawFrequenciesNormalized state
      (statePtr + DeflateState.blTree) 18

/-- At a resumable compressed-block boundary, `init_block` has cleared the
bit-length frequency table.  This is stronger than 16-bit normalization and
is required to rule out wraparound when the next two tree scans increment it. -/
def HuffmanBitLengthFrequenciesReset (state : Globals) (statePtr : Int) : Prop :=
  ∀ node, 0 ≤ node → node < 19 →
    PutByte.cell state
      (GenBitlen.treeAddress (statePtr + DeflateState.blTree) node 0) = 0

/-- `init_block` resets both cost accumulators before symbols are tallied.
The tally paths do not modify them, so this is a persistent, state-local
fact at every compressed block flush. -/
def HuffmanCostCountersReset (state : Globals) (statePtr : Int) : Prop :=
  PutByte.cell state (statePtr + DeflateState.optLen) = 0 ∧
    PutByte.cell state (statePtr + DeflateState.staticLen) = 0

/-- The rounded
byte count also covers a final `bi_windup`; `PendingCursorReady` supplies the
independent bound `bi_valid ≤ 16`. -/
def PendingBitBudget (state : Globals) (statePtr futureBits : Int) : Prop :=
  0 ≤ futureBits ∧
    PutByte.cell state (statePtr + DeflateState.pending) +
        (BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr)) + futureBits + 7) / 8 ≤
      PutByte.cell state (statePtr + DeflateState.pendingBufSize)

/-- Logical backend image retained while bytes are waiting in `pending_buf`.
`flush_pending` may return early with a nonempty pending suffix; resetting only
the two pending cursor fields recovers the backend state that existed after the
last completed block.  `ResumeStructural` remains stated on the real state, so
the readable pending suffix is never hidden by this normalization. -/
def resumeBackendState (state : Globals) (statePtr : Int) : Globals :=
  setField
    (setField state statePtr DeflateState.pending 0)
    statePtr DeflateState.pendingOut
    (PutByte.cell state (statePtr + DeflateState.pendingBuf))

/-- `flush_pending` begins by materializing every complete byte held in the
bit accumulator.  A public return therefore leaves fewer than eight live bits;
the next call's `TrFlushBits` is memory-idempotent. -/
def PendingBitsQuiescent (state : Globals) (statePtr : Int) : Prop :=
  BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr)) < 8
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def symbolBitCount (state : Globals) (statePtr index : Int) : Int :=
  let distance := CompressFixedBlock.symbolDistance state statePtr index
  let literal := CompressFixedBlock.symbolLiteral state statePtr index
  if distance = 0 then
    StaticLiteralBits.value literal
  else
    let lengthCode := LengthCode.value literal
    let adjusted := BV.binaryTotal 32 .sub distance 1
    let distanceCode := DistanceCode.value adjusted
    StaticLiteralBits.value (lengthCode + 257) +
      LengthExtra.value lengthCode + 5 + DistanceExtra.value distanceCode

/-- Exact number of bits emitted by the fixed-code block body, including the
mandatory end-of-block symbol. -/
def bitCount (state : Globals) (statePtr : Int) : Int :=
  let count : Nat := (PutByte.cell state (statePtr + DeflateState.symNext)).toNat / 3
  ((List.range count).map fun ordinal =>
    symbolBitCount state statePtr (3 * Int.ofNat ordinal)).sum +
      StaticLiteralBits.value 256
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Storage layout required by the literal-only `_tr_tally` call. -/
def SymbolLayout (state : Globals) (statePtr : Int) : Prop :=
  let symbolBuffer := PutByte.cell state (statePtr + DeflateState.symBuf)
  let symbolEnd := PutByte.cell state (statePtr + DeflateState.symEnd)
  let symbolNext := PutByte.cell state (statePtr + DeflateState.symNext)
  RegionValid state symbolBuffer symbolEnd ∧
    Disjoint statePtr DeflateState.size symbolBuffer symbolEnd ∧
    0 ≤ symbolNext ∧ symbolNext + 3 ≤ symbolEnd

/-- When a literal is available, the complete live window suffix consists of
bytes.  This is preserved when one byte is consumed and extended by
`fill_window` when more input is read. -/
def ActiveLiteralBytes (state : Globals) (statePtr : Int) : Prop :=
  PutByte.cell state (statePtr + DeflateState.lookahead) ≠ 0 →
    ByteString (region state
      (PutByte.cell state (statePtr + DeflateState.window) +
        PutByte.cell state (statePtr + DeflateState.strstart))
      (PutByte.cell state (statePtr + DeflateState.lookahead)))

/-- Persistent allocation equations shared by tallying and block flushing. -/
def StrategyBufferLayout (state : Globals) (statePtr : Int) : Prop :=
  let pendingBuffer := PutByte.cell state (statePtr + DeflateState.pendingBuf)
  let pendingSize := PutByte.cell state (statePtr + DeflateState.pendingBufSize)
  Disjoint statePtr DeflateState.size pendingBuffer pendingSize ∧
    PutByte.cell state (statePtr + DeflateState.pending) = 0 ∧
    PutByte.cell state (statePtr + DeflateState.pendingOut) = pendingBuffer ∧
    PutByte.cell state (statePtr + DeflateState.symBuf) = pendingBuffer +
      PutByte.cell state (statePtr + DeflateState.litBufsize) ∧
    128 ≤ PutByte.cell state (statePtr + DeflateState.litBufsize) ∧
    PutByte.cell state (statePtr + DeflateState.litBufsize) ≤ 32768 ∧
    pendingSize = 4 * PutByte.cell state (statePtr + DeflateState.litBufsize) ∧
    PutByte.cell state (statePtr + DeflateState.symEnd) =
      3 * (PutByte.cell state (statePtr + DeflateState.litBufsize) - 1)

/-- The caller-owned output suffix at a block-flush site.  The two link equalities also identify the pointer used internally by
`flush_pending` with the strategy's `statePtr` and `strm`. -/
structure OutputSliceReady (state : Globals) (statePtr strm : Int) : Prop where
  streamField : PutByte.cell state (statePtr + DeflateState.strm) = strm
  stateLink : PutByte.cell state (strm + ZStream.state) = statePtr
  available : FillWindow.UInt32 (PutByte.cell state (strm + ZStream.availOut))
  outputValid : RegionValid state
    (PutByte.cell state (strm + ZStream.nextOut))
    (BV.norm 32 (PutByte.cell state (strm + ZStream.availOut)))
  outputUser : GenBitlen.UserRegion state
    (PutByte.cell state (strm + ZStream.nextOut))
    (BV.norm 32 (PutByte.cell state (strm + ZStream.availOut)))
  stateOutputDisjoint : Disjoint statePtr DeflateState.size
    (PutByte.cell state (strm + ZStream.nextOut))
    (BV.norm 32 (PutByte.cell state (strm + ZStream.availOut)))
  outputStreamDisjoint : Disjoint
    (PutByte.cell state (strm + ZStream.nextOut))
    (BV.norm 32 (PutByte.cell state (strm + ZStream.availOut)))
    strm ZStream.size
  outputWindowDisjoint : Disjoint
    (PutByte.cell state (strm + ZStream.nextOut))
    (BV.norm 32 (PutByte.cell state (strm + ZStream.availOut)))
    (PutByte.cell state (statePtr + DeflateState.window))
    (PutByte.cell state (statePtr + DeflateState.windowSize))
  outputHeadDisjoint : Disjoint
    (PutByte.cell state (strm + ZStream.nextOut))
    (BV.norm 32 (PutByte.cell state (strm + ZStream.availOut)))
    (PutByte.cell state (statePtr + DeflateState.head))
    (PutByte.cell state (statePtr + DeflateState.hashSize))
  outputPreviousDisjoint : Disjoint
    (PutByte.cell state (strm + ZStream.nextOut))
    (BV.norm 32 (PutByte.cell state (strm + ZStream.availOut)))
    (PutByte.cell state (statePtr + DeflateState.prev))
    (PutByte.cell state (statePtr + DeflateState.wSize))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def HuffmanBackendReady (state : Globals) (statePtr : Int) : Prop :=
  FillWindow.SymbolLayout state statePtr ∧
    FillWindow.ActiveLiteralBytes state statePtr ∧
    FillWindow.StrategyBufferLayout state statePtr ∧
    SymbolPrefixBytes state statePtr ∧
    SymbolFrequenciesMatch state statePtr ∧
    HuffmanFrequenciesNormalized state statePtr ∧
    HuffmanCostCountersReset state statePtr ∧
    PutByte.cell state (statePtr + DeflateState.symNext) % 3 = 0 ∧
    GenBitlen.activeNode state (statePtr + DeflateState.dynLtree) 256 ∧
    BuildTree.paddedLeafCount state
        (statePtr + DeflateState.dynLtree) 286 ≤ 2 ^ (15 : Nat) ∧
    BuildTree.paddedLeafCount state
        (statePtr + DeflateState.dynDtree) 30 ≤ 2 ^ (15 : Nat) ∧
    GenBitlen.ArenaReady state ∧
    state.vars "heap_top" + 16 ≤ state.vars "mem_cap" ∧
    RegionValid state (state.vars "heap_top") 16 ∧
    BuildTree.WorkspaceSeparated state statePtr
      (statePtr + DeflateState.dynLtree) (statePtr + DeflateState.lDesc) 286 ∧
    BuildTree.WorkspaceSeparated state statePtr
      (statePtr + DeflateState.dynDtree) (statePtr + DeflateState.dDesc) 30 ∧
    BuildTree.WorkspaceSeparated state statePtr
      (statePtr + DeflateState.blTree) (statePtr + DeflateState.blDesc) 19 ∧
    PutByte.cell state (statePtr + DeflateState.blockStart) ≤
      PutByte.cell state (statePtr + DeflateState.strstart) ∧
    PendingBitBudget state statePtr
      (FillWindow.bitCount state statePtr + 11)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Flush-independent resume state which must survive a `fill_window` call on
the Huffman path.  -/
def HuffmanResumeFacts (state : Globals) (statePtr : Int) : Prop :=
  FillWindow.HuffmanBackendReady
      (FillWindow.resumeBackendState state statePtr) statePtr ∧
    FillWindow.HuffmanBitLengthFrequenciesReset
      (FillWindow.resumeBackendState state statePtr) statePtr ∧
    FillWindow.PendingBitsQuiescent state statePtr ∧
    FillWindow.StrategyArenaLayout state statePtr ∧
    FillWindow.OutputSliceReady state statePtr
      (PutByte.cell state (statePtr + DeflateState.strm))

/-- Keeping this frame explicit lets a strategy retain
its dispatch discriminator across a resumed fill call. -/
def StrategySelectionPreserved (before after : Globals) (statePtr : Int) : Prop :=
  PutByte.cell after (statePtr + DeflateState.level) =
      PutByte.cell before (statePtr + DeflateState.level) ∧
    PutByte.cell after (statePtr + DeflateState.strategy) =
      PutByte.cell before (statePtr + DeflateState.strategy)

def LookaheadMonotone (before after : Globals) (statePtr : Int) : Prop :=
  PutByte.cell before (statePtr + DeflateState.lookahead) ≤
    PutByte.cell after (statePtr + DeflateState.lookahead)

/-- Neutral frame for the slow strategy's current-match start condition.
The window geometry is kept as an explicit premise because it is precisely
what rules out a slide from moving a positive `strstart` to zero. -/
def CurrentMatchStartPreserved (before after : Globals)
    (statePtr : Int) : Prop :=
  FillWindow.Window15Geometry before statePtr →
    (BV.relation 32 .ule 3
          (PutByte.cell before (statePtr + DeflateState.matchLength)) = true →
        0 < PutByte.cell before (statePtr + DeflateState.strstart)) →
      BV.relation 32 .ule 3
          (PutByte.cell after (statePtr + DeflateState.matchLength)) = true →
        0 < PutByte.cell after (statePtr + DeflateState.strstart)

def InsertReady (before after : Globals) (statePtr : Int) : Prop :=
  (BV.relation 32 .ule 3
        (PutByte.cell before (statePtr + DeflateState.lookahead)) = true →
      PutByte.cell before (statePtr + DeflateState.insert) = 0) →
    BV.relation 32 .ule 3
        (PutByte.cell after (statePtr + DeflateState.lookahead)) = true →
      PutByte.cell after (statePtr + DeflateState.insert) = 0

def PreviousDistanceReady (before after : Globals) (statePtr : Int) : Prop :=
  FillWindow.Window15Geometry before statePtr →
    (BV.relation 32 .ule 3
          (PutByte.cell before (statePtr + DeflateState.matchLength)) = true →
        let distance := BV.binaryTotal 32 .sub
          (BV.binaryTotal 32 .sub
            (PutByte.cell before (statePtr + DeflateState.strstart)) 1)
          (PutByte.cell before (statePtr + DeflateState.matchStart))
        1 ≤ distance ∧ distance < 65536) →
      BV.relation 32 .ule 3
          (PutByte.cell after (statePtr + DeflateState.matchLength)) = true →
        let distance := BV.binaryTotal 32 .sub
          (BV.binaryTotal 32 .sub
            (PutByte.cell after (statePtr + DeflateState.strstart)) 1)
          (PutByte.cell after (statePtr + DeflateState.matchStart))
        1 ≤ distance ∧ distance < 65536

def DelayedLiteralReady (before after : Globals) (statePtr : Int) : Prop :=
  FillWindow.Window15Geometry before statePtr →
    (PutByte.cell before (statePtr + DeflateState.matchAvailable) ≠ 0 →
      let address := PutByte.cell before (statePtr + DeflateState.window) +
        PutByte.cell before (statePtr + DeflateState.strstart) - 1
      0 < PutByte.cell before (statePtr + DeflateState.strstart) ∧
        RegionValid before address 1 ∧
        0 ≤ PutByte.cell before address ∧ PutByte.cell before address < 256) →
      PutByte.cell after (statePtr + DeflateState.matchAvailable) ≠ 0 →
        let address := PutByte.cell after (statePtr + DeflateState.window) +
          PutByte.cell after (statePtr + DeflateState.strstart) - 1
        0 < PutByte.cell after (statePtr + DeflateState.strstart) ∧
          RegionValid after address 1 ∧
          0 ≤ PutByte.cell after address ∧ PutByte.cell after address < 256
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FillWindow
end
