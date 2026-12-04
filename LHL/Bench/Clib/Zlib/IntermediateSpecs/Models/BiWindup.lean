-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutShort

/-!
# `bi_windup`: definitions

The definitions filed under `BiWindup` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/BiWindup.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BiWindup
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def biBufAddr (statePtr : Int) : Int :=
  statePtr + DeflateState.biBuf

def biValidAddr (statePtr : Int) : Int :=
  statePtr + DeflateState.biValid
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BiWindup
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BiWindup
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def effect (state : Globals) (statePtr : Int) : Globals :=
  let valid := BV.norm 32 (PutByte.cell state (biValidAddr statePtr))
  let buffer := PutByte.cell state (biBufAddr statePtr)
  let emitted :=
    if BV.relation 32 .ult 8 valid then
      PutShort.effect state statePtr buffer
    else if BV.relation 32 .ult 0 valid then
      PutByte.effect state statePtr buffer
    else state
  PutByte.setCell (PutByte.setCell emitted (biBufAddr statePtr) 0) (biValidAddr statePtr) 0

def Ready (state : Globals) (statePtr : Int) : Prop :=
  PutByte.ValidRead state (biBufAddr statePtr) 1 ∧
    PutByte.ValidRead state (biValidAddr statePtr) 1 ∧
    let valid := BV.norm 32 (PutByte.cell state (biValidAddr statePtr))
    let buffer := PutByte.cell state (biBufAddr statePtr)
    (if BV.relation 32 .ult 8 valid then
      PutShort.Ready state statePtr buffer
    else if BV.relation 32 .ult 0 valid then
      PutByte.Ready state statePtr
    else True)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BiWindup
end
