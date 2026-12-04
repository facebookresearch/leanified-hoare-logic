-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `updatewindow`: definitions

The definitions filed under `UpdateWindow` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/UpdateWindow.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.UpdateWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def MemoryFrame (before after : Globals) : Prop :=
  (∀ name, name ≠ "heap_top" -> after.vars name = before.vars name) ∧
    (∀ name, name ≠ "mem" -> after.arrs name = before.arrs name) ∧
    (memory after).length = (memory before).length

def allocationSize (state : Globals) (statePtr : Int) : Int :=
  BV.binaryTotal 32 .shl 1 (PutByte.cell state (statePtr + InflateState.wbits))

def windowSize (state : Globals) (statePtr : Int) : Int :=
  let current := BV.norm 32 (PutByte.cell state (statePtr + InflateState.wsize))
  if current = 0 then
    BV.binaryTotal 32 .shl 1 (PutByte.cell state (statePtr + InflateState.wbits))
  else current

def AddressInRegion (address base length : Int) : Prop :=
  base ≤ address ∧ address < base + length

/-- Every cell that a successful `updatewindow` call may modify: inflate
state metadata, the old and resulting window regions, and freshly allocated
arena storage. -/
def WriteFootprint (before after : Globals) (statePtr address : Int) : Prop :=
  AddressInRegion address statePtr InflateState.size ∨
    AddressInRegion address
      (PutByte.cell before (statePtr + InflateState.window))
      (if PutByte.cell before (statePtr + InflateState.window) = 0 then 0
        else windowSize before statePtr) ∨
    AddressInRegion address
      (PutByte.cell after (statePtr + InflateState.window))
      (if PutByte.cell after (statePtr + InflateState.window) = 0 then 0
        else windowSize after statePtr) ∨
    AddressInRegion address (before.vars "heap_top")
      (after.vars "heap_top" - before.vars "heap_top")

def ExactMemoryFrame (before after : Globals) (statePtr : Int) : Prop :=
  MemoryFrame before after ∧
    before.vars "heap_top" ≤ after.vars "heap_top" ∧
    ∀ address, ¬ WriteFootprint before after statePtr address →
      PutByte.cell after address = PutByte.cell before address

/-- Exact frame inside the inflate-state object.  Only the four window
management fields may be changed by `updatewindow`. -/
def StableStateFields (before after : Globals) (statePtr : Int) : Prop :=
  ∀ offset, 0 ≤ offset → offset < InflateState.size →
    offset ≠ InflateState.window → offset ≠ InflateState.wsize →
    offset ≠ InflateState.wnext → offset ≠ InflateState.whave →
    PutByte.cell after (statePtr + offset) = PutByte.cell before (statePtr + offset)

/-- `updatewindow` never mutates the public `z_stream` record. -/
def StableStreamFields (before after : Globals) (strm : Int) : Prop :=
  ∀ offset, 0 ≤ offset → offset < ZStream.size →
    PutByte.cell after (strm + offset) = PutByte.cell before (strm + offset)

def retainedCopy (state : Globals) (statePtr copy : Int) : Int :=
  let size := windowSize state statePtr
  if BV.relation 32 .ule size copy then size else BV.norm 32 copy

/-- Exact cursor evolution and preservation of the part of the old circular
history which is not overwritten by the new output chunk.  The existing
`Post` byte clause supplies the complementary copied suffix.  -/
def WindowHistoryAppend (before after : Globals)
    (strm endPtr copy : Int) : Prop :=
  let statePtr := PutByte.cell before (strm + ZStream.state)
  let size := (BV.norm 32 (PutByte.cell after
    (statePtr + InflateState.wsize))).toNat
  let oldHave := if PutByte.cell before (statePtr + InflateState.window) = 0 then 0
    else (BV.norm 32 (PutByte.cell before
      (statePtr + InflateState.whave))).toNat
  let oldNext := if PutByte.cell before (statePtr + InflateState.window) = 0 then 0
    else (BV.norm 32 (PutByte.cell before
      (statePtr + InflateState.wnext))).toNat
  let newHave := (BV.norm 32 (PutByte.cell after
    (statePtr + InflateState.whave))).toNat
  let newNext := (BV.norm 32 (PutByte.cell after
    (statePtr + InflateState.wnext))).toNat
  let kept := min size copy.toNat
  ((PutByte.cell before (statePtr + InflateState.window) = 0 ∧
      BV.norm 32 (PutByte.cell before (statePtr + InflateState.wsize)) = 0) ∨
    (PutByte.cell before (statePtr + InflateState.window) ≠ 0 ∧
      BV.norm 32 (PutByte.cell before (statePtr + InflateState.wsize)) ≠ 0)) →
    newHave = min size (oldHave + copy.toNat) ∧
      newNext = (if size ≤ copy.toNat then 0
        else (oldNext + copy.toNat) % size) ∧
      ∀ index, index < newHave - kept →
        BV.norm 8 (PutByte.cell after
          (PutByte.cell after (statePtr + InflateState.window) +
            Int.ofNat ((newNext + size - newHave + index) % size))) =
          BV.norm 8 (PutByte.cell before
            (PutByte.cell before (statePtr + InflateState.window) +
              Int.ofNat ((oldNext + size - oldHave +
                (oldHave - (newHave - kept) + index)) % size)))

/-- `updatewindow` either reuses the existing circular buffer or installs the
buffer returned at the pre-call heap frontier.  Callers that keep the inline
state below that frontier can therefore preserve `OrderedInternalStorage`. -/
def WindowPointerEvolution (before after : Globals) (strm : Int) : Prop :=
  let statePtr := PutByte.cell before (strm + ZStream.state)
  (PutByte.cell before (statePtr + InflateState.window) ≠ 0 ∧
      PutByte.cell after (statePtr + InflateState.window) =
        PutByte.cell before (statePtr + InflateState.window)) ∨
    (PutByte.cell before (statePtr + InflateState.window) = 0 ∧
      PutByte.cell after (statePtr + InflateState.window) = before.vars "heap_top")

def allocationFails (state : Globals) (statePtr : Int) : Prop :=
  PutByte.cell state (statePtr + InflateState.window) = 0 ∧
    (allocationSize state statePtr < 0 ∨
      state.vars "mem_cap" <
        state.vars "heap_top" + allocationSize state statePtr)

def WindowBounds (state : Globals) (statePtr size : Int) : Prop :=
  0 < size ∧ size <= 32768 ∧
    0 <= PutByte.cell state (statePtr + InflateState.wnext) ∧
    PutByte.cell state (statePtr + InflateState.wnext) < size ∧
    0 <= PutByte.cell state (statePtr + InflateState.whave) ∧
    PutByte.cell state (statePtr + InflateState.whave) <= size ∧
    (PutByte.cell state (statePtr + InflateState.whave) = size ∨
      PutByte.cell state (statePtr + InflateState.whave) =
        PutByte.cell state (statePtr + InflateState.wnext))

def RegionsReady (state : Globals) (statePtr source copy window size : Int) : Prop :=
  RegionValid state window size ∧
    PairwiseDisjoint
      [(statePtr, InflateState.size), (source, copy), (window, size)]

def Ready (state : Globals) (strm endPtr copy : Int) : Prop :=
  RegionValid state strm ZStream.size ∧
    let statePtr := PutByte.cell state (strm + ZStream.state)
    let size := windowSize state statePtr
    let rawSize := PutByte.cell state (statePtr + InflateState.wsize)
    let window := PutByte.cell state (statePtr + InflateState.window)
    let source := endPtr - copy
    RegionValid state statePtr InflateState.size ∧
      (rawSize = 0 ∨ rawSize = size) ∧
      0 <= copy ∧ copy < 4294967296 ∧ copy <= endPtr ∧
      0 < size ∧ size <= 32768 ∧ size < 4294967296 ∧
      RegionValid state source copy ∧
      (window ≠ 0 -> WindowBounds state statePtr size) ∧
      (window = 0 ->
        GenBitlen.ArenaReady state ∧
          (allocationFails state statePtr ∨
            (allocationSize state statePtr = size ∧
              (rawSize = 0 ∨ WindowBounds state statePtr size) ∧
              RegionsReady state statePtr source copy
                (state.vars "heap_top") size))) ∧
      (window ≠ 0 -> RegionsReady state statePtr source copy window size) ∧
      Disjoint strm ZStream.size statePtr InflateState.size ∧
      GenBitlen.UserRegion state strm ZStream.size ∧
      (window ≠ 0 → Disjoint strm ZStream.size window size)

def Post (before after : Globals) (strm endPtr copy result : Int) : Prop :=
  let statePtr := PutByte.cell before (strm + ZStream.state)
  let size := windowSize before statePtr
  let kept := retainedCopy before statePtr copy
  (allocationFails before statePtr -> result = 1 ∧ after = before) ∧
    (¬ allocationFails before statePtr ->
      result = 0 ∧ ExactMemoryFrame before after statePtr ∧
        after.vars "heap_top" = (if
          PutByte.cell before (statePtr + InflateState.window) = 0 then
            before.vars "heap_top" + allocationSize before statePtr
          else before.vars "heap_top") ∧
        region after (endPtr - copy) copy =
          region before (endPtr - copy) copy ∧
        PutByte.cell after (statePtr + InflateState.wsize) = size ∧
        0 <= PutByte.cell after (statePtr + InflateState.whave) ∧
        PutByte.cell after (statePtr + InflateState.whave) <= size ∧
        0 <= PutByte.cell after (statePtr + InflateState.wnext) ∧
        PutByte.cell after (statePtr + InflateState.wnext) < size ∧
        RegionValid after (PutByte.cell after (statePtr + InflateState.window)) size ∧
        (∀ index, index < kept.toNat ->
          let logical := BV.binaryTotal 32 .urem
            (PutByte.cell after (statePtr + InflateState.wnext) + size - kept +
              Int.ofNat index) size
          BV.norm 8 (PutByte.cell after
            (PutByte.cell after (statePtr + InflateState.window) + logical)) =
            BV.norm 8 (PutByte.cell before (endPtr - kept + Int.ofNat index))) ∧
        StableStateFields before after statePtr ∧
        StableStreamFields before after strm ∧
        WindowHistoryAppend before after strm endPtr copy ∧
        WindowPointerEvolution before after strm)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.UpdateWindow
end
