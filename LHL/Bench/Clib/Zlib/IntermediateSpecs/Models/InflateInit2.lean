-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateReset2
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `inflateInit2`: definitions

The definitions filed under `InflateInit2` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/InflateInit2.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def versionRejected (state : Globals) (version streamSize : Int) : Bool :=
  if version = 0 then true
  else if BV.norm 8 (PutByte.cell state version) ≠ 49 then true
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

def initializeState (state : Globals) (strm statePtr : Int) : Globals :=
  let stream := PutByte.setCell state (strm + ZStream.state) statePtr
  let back := PutByte.setCell stream (statePtr + InflateState.strm) strm
  let window := PutByte.setCell back (statePtr + InflateState.window) 0
  PutByte.setCell window (statePtr + InflateState.mode) InflateState.HEAD

def arenaAllocate (state : Globals) (cells : Int) : Int × Globals :=
  if cells < 0 ∨ state.vars "mem_cap" < state.vars "heap_top" + cells then
    (-1, state)
  else
    (state.vars "heap_top",
      state.setVar "heap_top" (state.vars "heap_top" + cells))

def outcome (state : Globals) (strm windowBits version streamSize : Int) :
    Int × Globals :=
  if versionRejected state version streamSize then
    (Constants.Z_VERSION_ERROR, state)
  else if strm = 0 then (Constants.Z_STREAM_ERROR, state)
  else
    let validated := validateEffect state strm
    let allocation := arenaAllocate validated InflateState.size
    if allocation.1 < 0 then (Constants.Z_MEM_ERROR, allocation.2)
    else
      let initialized := initializeState allocation.2 strm allocation.1
      let returned := InflateReset2.result initialized strm windowBits
      let reset := InflateReset2.effect initialized strm windowBits
      if returned = Constants.Z_OK then (returned, reset)
      else (returned, PutByte.setCell reset (strm + ZStream.state) 0)

def Ready (state : Globals) (strm windowBits version streamSize : Int) : Prop :=
  (version = 0 ∨ PutByte.ValidRead state version 1) ∧
    (versionRejected state version streamSize = false → strm ≠ 0 →
      PutByte.ValidWrite state strm ZStream.size ∧ GenBitlen.ArenaReady state ∧
        let validated := validateEffect state strm
        let allocation := arenaAllocate validated InflateState.size
        allocation.1 < 0 ∨
          (PutByte.ValidWrite allocation.2 allocation.1 InflateState.size ∧
            InflateReset2.Ready
              (initializeState allocation.2 strm allocation.1)
              strm windowBits))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit2
end
