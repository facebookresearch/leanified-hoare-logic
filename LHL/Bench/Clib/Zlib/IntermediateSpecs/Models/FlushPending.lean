-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrFlushBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Zmemcpy

/-!
# `flush_pending`: definitions

The definitions filed under `FlushPending` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/FlushPending.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FlushPending
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def u32Ult (left right : Int) : Bool := BV.relation 32 .ult left right

def u32Eq (left right : Int) : Bool := BV.relation 32 .eq left right

def u64Eq (left right : Int) : Bool := BV.relation 64 .eq left right

def length (state : Globals) (strm statePtr : Int) : Int :=
  let pending := BV.norm 32 (PutByte.cell state (statePtr + DeflateState.pending))
  let available := PutByte.cell state (strm + ZStream.availOut)
  if u32Ult available pending then BV.norm 32 available else pending

def effect (state : Globals) (strm : Int) : Globals :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  let bitsFlushed := TrFlushBits.effect state statePtr
  let copyLength := length bitsFlushed strm statePtr
  if u32Eq copyLength 0 then bitsFlushed
  else
    let dest := PutByte.cell bitsFlushed (strm + ZStream.nextOut)
    let source := PutByte.cell bitsFlushed (statePtr + DeflateState.pendingOut)
    let copied := Zmemcpy.withMemory bitsFlushed
      (Zmemcpy.copyMemory (memory bitsFlushed) dest source copyLength)
    let nextOut := PutByte.setCell copied (strm + ZStream.nextOut)
      (PutByte.cell copied (strm + ZStream.nextOut) + copyLength)
    let pendingOut := PutByte.setCell nextOut (statePtr + DeflateState.pendingOut)
      (PutByte.cell nextOut (statePtr + DeflateState.pendingOut) + copyLength)
    let totalOut := PutByte.setCell pendingOut (strm + ZStream.totalOut)
      (BV.binaryTotal 64 .add
        (PutByte.cell pendingOut (strm + ZStream.totalOut)) copyLength)
    let availOut := PutByte.setCell totalOut (strm + ZStream.availOut)
      (BV.binaryTotal 32 .sub
        (PutByte.cell totalOut (strm + ZStream.availOut)) copyLength)
    let pending := PutByte.setCell availOut (statePtr + DeflateState.pending)
      (BV.binaryTotal 64 .sub
        (PutByte.cell availOut (statePtr + DeflateState.pending)) copyLength)
    if u64Eq (PutByte.cell pending (statePtr + DeflateState.pending)) 0 then
      PutByte.setCell pending (statePtr + DeflateState.pendingOut)
        (PutByte.cell pending (statePtr + DeflateState.pendingBuf))
    else pending

def Ready (state : Globals) (strm : Int) : Prop :=
  PutByte.ValidRead state strm ZStream.size ∧
    let statePtr := PutByte.cell state (strm + ZStream.state)
    PutByte.ValidRead state statePtr DeflateState.size ∧
      TrFlushBits.Ready state statePtr ∧
      let bitsFlushed := TrFlushBits.effect state statePtr
      let copyLength := length bitsFlushed strm statePtr
      if u32Eq copyLength 0 then True
      else
        let dest := PutByte.cell bitsFlushed (strm + ZStream.nextOut)
        let source := PutByte.cell bitsFlushed (statePtr + DeflateState.pendingOut)
        PutByte.ValidWrite bitsFlushed dest copyLength ∧
          PutByte.ValidRead bitsFlushed source copyLength
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FlushPending
end
