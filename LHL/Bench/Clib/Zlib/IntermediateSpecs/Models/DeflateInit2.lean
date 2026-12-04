-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateReset
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateResetKeep
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `deflateInit2`: definitions

The definitions filed under `DeflateInit2` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateInit2.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def versionRejected (state : Globals) (version streamSize : Int) : Bool :=
  if version = 0 then true
  else if PutByte.cell state version ≠ PutByte.cell state StaticMemory.versionAddr then true
  else decide (streamSize ≠ ZStream.size)

def validateEffect (state : Globals) (strm : Int) : Globals :=
  let msg := PutByte.setCell state (strm + ZStream.msg) 0
  let allocator :=
    if PutByte.cell msg (strm + ZStream.zalloc) = 0 then
      let withAlloc := PutByte.setCell msg (strm + ZStream.zalloc) 1
      PutByte.setCell withAlloc (strm + ZStream.opaqueField) 0
    else msg
  if PutByte.cell allocator (strm + ZStream.zfree) = 0 then
    PutByte.setCell allocator (strm + ZStream.zfree) 1
  else allocator

def normalizeArgs (level method windowBits memLevel strategy : Int) :
    Option (Int × Int × Int) :=
  let levelValue := if level = Constants.Z_DEFAULT_COMPRESSION then 6 else level
  let normalized :=
    if windowBits < 0 then
      if windowBits < -15 then none else some (0, -windowBits)
    else some (1, windowBits)
  match normalized with
  | none => none
  | some (wrap, bitsBeforeEight) =>
      if memLevel < 1 ∨ 9 < memLevel ∨ method ≠ Constants.Z_DEFLATED ∨
          bitsBeforeEight < 8 ∨ 15 < bitsBeforeEight ∨ levelValue < 0 ∨
          9 < levelValue ∨ strategy < 0 ∨ Constants.Z_FIXED < strategy ∨
          (bitsBeforeEight = 8 ∧ wrap ≠ 1) then none
      else
        let bits := if bitsBeforeEight = 8 then 9 else bitsBeforeEight
        some (levelValue, wrap, bits)

def arenaAllocate (state : Globals) (cells : Int) : Int × Globals :=
  if cells < 0 ∨ state.vars "mem_cap" < state.vars "heap_top" + cells then
    (-1, state)
  else
    (state.vars "heap_top",
      state.setVar "heap_top" (state.vars "heap_top" + cells))

def initializeState (state : Globals) (strm statePtr wrap windowBits
    memLevel : Int) : Globals :=
  let stream := PutByte.setCell state (strm + ZStream.state) statePtr
  let back := PutByte.setCell stream (statePtr + DeflateState.strm) strm
  let status := PutByte.setCell back (statePtr + DeflateState.status)
    DeflateState.INIT_STATE
  let withWrap := PutByte.setCell status (statePtr + DeflateState.wrap) wrap
  let gzhead := PutByte.setCell withWrap (statePtr + DeflateState.gzhead) 0
  let wbits := PutByte.setCell gzhead (statePtr + DeflateState.wBits)
    (BV.norm 32 windowBits)
  let wsizeValue := BV.binaryTotal 32 .shl 1 windowBits
  let wsize := PutByte.setCell wbits (statePtr + DeflateState.wSize) wsizeValue
  let wmask := PutByte.setCell wsize (statePtr + DeflateState.wMask)
    (BV.binaryTotal 32 .sub (PutByte.cell wsize (statePtr + DeflateState.wSize)) 1)
  let hashBitsValue := BV.binaryTotal 32 .add memLevel 7
  let hashBits := PutByte.setCell wmask (statePtr + DeflateState.hashBits) hashBitsValue
  let hashSizeValue := BV.binaryTotal 32 .shl 1
    (PutByte.cell hashBits (statePtr + DeflateState.hashBits))
  let hashSize := PutByte.setCell hashBits (statePtr + DeflateState.hashSize) hashSizeValue
  let hashMask := PutByte.setCell hashSize (statePtr + DeflateState.hashMask)
    (BV.binaryTotal 32 .sub (PutByte.cell hashSize (statePtr + DeflateState.hashSize)) 1)
  let hashShift := PutByte.setCell hashMask (statePtr + DeflateState.hashShift)
    (BV.binaryTotal 32 .udiv
      (BV.binaryTotal 32 .add
        (PutByte.cell hashMask (statePtr + DeflateState.hashBits)) 2) 3)
  let highWater := PutByte.setCell hashShift (statePtr + DeflateState.highWater) 0
  PutByte.setCell highWater (statePtr + DeflateState.litBufsize)
    (BV.binaryTotal 32 .shl 1 (BV.binaryTotal 32 .add memLevel 6))

structure BufferAllocation where
  state : Globals
  window : Int
  previous : Int
  head : Int
  pending : Int

def allocateBuffers (state : Globals) (statePtr : Int) : BufferAllocation :=
  let windowCells := BV.binaryTotal 32 .mul
    (PutByte.cell state (statePtr + DeflateState.wSize)) 2
  let windowAllocation := arenaAllocate state windowCells
  let previousCells := PutByte.cell windowAllocation.2 (statePtr + DeflateState.wSize)
  let previousAllocation := arenaAllocate windowAllocation.2 previousCells
  let headCells := PutByte.cell previousAllocation.2 (statePtr + DeflateState.hashSize)
  let headAllocation := arenaAllocate previousAllocation.2 headCells
  let pendingCells := BV.binaryTotal 32 .mul
    (PutByte.cell headAllocation.2 (statePtr + DeflateState.litBufsize)) 4
  let pendingAllocation := arenaAllocate headAllocation.2 pendingCells
  { state := pendingAllocation.2
    window := windowAllocation.1
    previous := previousAllocation.1
    head := headAllocation.1
    pending := pendingAllocation.1 }

def allocationSucceeded (allocation : BufferAllocation) : Bool :=
  decide (0 <= allocation.window ∧ 0 <= allocation.previous ∧
    0 <= allocation.head ∧ 0 <= allocation.pending)

def installBuffers (allocation : BufferAllocation) (statePtr : Int) : Globals :=
  let window := PutByte.setCell allocation.state (statePtr + DeflateState.window)
    allocation.window
  let previous := PutByte.setCell window (statePtr + DeflateState.prev)
    allocation.previous
  let head := PutByte.setCell previous (statePtr + DeflateState.head) allocation.head
  let pending := PutByte.setCell head (statePtr + DeflateState.pendingBuf)
    allocation.pending
  let pendingSize := PutByte.setCell pending (statePtr + DeflateState.pendingBufSize)
    (BV.binaryTotal 64 .mul
      (PutByte.cell pending (statePtr + DeflateState.litBufsize)) 4)
  let symBuf := PutByte.setCell pendingSize (statePtr + DeflateState.symBuf)
    (allocation.pending + PutByte.cell pendingSize (statePtr + DeflateState.litBufsize))
  PutByte.setCell symBuf (statePtr + DeflateState.symEnd)
    (BV.binaryTotal 32 .mul
      (BV.binaryTotal 32 .sub (PutByte.cell symBuf (statePtr + DeflateState.litBufsize)) 1)
      3)

def outcome (state : Globals) (strm level method windowBits memLevel
    strategy version streamSize : Int) : Int × Globals :=
  if versionRejected state version streamSize then
    (Constants.Z_VERSION_ERROR, state)
  else if strm = 0 then (Constants.Z_STREAM_ERROR, state)
  else
    let validated := validateEffect state strm
    match normalizeArgs level method windowBits memLevel strategy with
    | none => (Constants.Z_STREAM_ERROR, validated)
    | some (levelValue, wrap, bits) =>
        let stateAllocation := arenaAllocate validated DeflateState.size
        let statePtr := stateAllocation.1
        if statePtr < 0 then (Constants.Z_MEM_ERROR, stateAllocation.2)
        else
          let initialized := initializeState stateAllocation.2 strm statePtr
            wrap bits memLevel
          let buffers := allocateBuffers initialized statePtr
          if allocationSucceeded buffers then
            let installed := installBuffers buffers statePtr
            let withLevel := PutByte.setCell installed (statePtr + DeflateState.level)
              levelValue
            let withStrategy := PutByte.setCell withLevel (statePtr + DeflateState.strategy)
              strategy
            let configured := PutByte.setCell withStrategy (statePtr + DeflateState.method)
              (BV.norm 8 method)
            (DeflateResetKeep.result configured strm,
              DeflateReset.effect configured strm)
          else
            (Constants.Z_MEM_ERROR,
              PutByte.setCell buffers.state (statePtr + DeflateState.status)
                DeflateState.FINISH_STATE)

def Ready (state : Globals) (strm level method windowBits memLevel
    strategy version streamSize : Int) : Prop :=
  (version = 0 ∨
    (RegionValid state version 1 ∧ RegionValid state StaticMemory.versionAddr 1)) ∧
  (versionRejected state version streamSize = false -> strm ≠ 0 ->
    RegionValid state strm ZStream.size ∧ GenBitlen.ArenaReady state ∧
      ∀ levelValue wrap bits,
        normalizeArgs level method windowBits memLevel strategy =
            some (levelValue, wrap, bits) ->
          let validated := validateEffect state strm
          let stateAllocation := arenaAllocate validated DeflateState.size
          stateAllocation.1 < 0 ∨
            (RegionValid stateAllocation.2 stateAllocation.1 DeflateState.size ∧
              let initialized := initializeState stateAllocation.2 strm
                stateAllocation.1 wrap bits memLevel
              let buffers := allocateBuffers initialized stateAllocation.1
              (allocationSucceeded buffers = false ∨
                DeflateReset.Ready
                  (let installed := installBuffers buffers stateAllocation.1
                   let withLevel := PutByte.setCell installed
                     (stateAllocation.1 + DeflateState.level) levelValue
                   let withStrategy := PutByte.setCell withLevel
                     (stateAllocation.1 + DeflateState.strategy) strategy
                   PutByte.setCell withStrategy (stateAllocation.1 + DeflateState.method)
                     (BV.norm 8 method)) strm)))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit2
end
