-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutShort

/-!
# `tr_flush_bits`: definitions

The definitions filed under `TrFlushBits` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/TrFlushBits.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBits
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def effect (state : Globals) (statePtr : Int) : Globals :=
  let valid := BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr))
  let buffer := PutByte.cell state (BiWindup.biBufAddr statePtr)
  if BV.relation 32 .eq valid 16 then
    let emitted := PutShort.effect state statePtr buffer
    PutByte.setCell (PutByte.setCell emitted (BiWindup.biBufAddr statePtr) 0) (BiWindup.biValidAddr statePtr) 0
  else if BV.relation 32 .ule 8 valid then
    let emitted := PutByte.effect state statePtr buffer
    let shifted := PutByte.setCell emitted (BiWindup.biBufAddr statePtr)
      (BV.binaryTotal 16 .lshr (PutByte.cell emitted (BiWindup.biBufAddr statePtr)) 8)
    PutByte.setCell shifted (BiWindup.biValidAddr statePtr)
      (BV.binaryTotal 32 .sub valid 8)
  else state

def Ready (state : Globals) (statePtr : Int) : Prop :=
  PutByte.ValidRead state (BiWindup.biBufAddr statePtr) 1 ∧
    PutByte.ValidRead state (BiWindup.biValidAddr statePtr) 1 ∧
    let valid := BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr))
    let buffer := PutByte.cell state (BiWindup.biBufAddr statePtr)
    (if BV.relation 32 .eq valid 16 then
      PutShort.Ready state statePtr buffer
    else if BV.relation 32 .ule 8 valid then
      PutByte.Ready state statePtr
    else True)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBits
end
