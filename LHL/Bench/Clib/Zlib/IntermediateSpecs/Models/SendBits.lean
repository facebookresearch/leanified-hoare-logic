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
# `send_bits`: definitions

The definitions filed under `SendBits` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/SendBits.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendBits
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def spills (valid length : Int) : Bool :=
  BV.relation 32 .ult (BV.binaryTotal 32 .sub 16 length) valid

def merged (buffer value valid : Int) : Int :=
  BV.binaryTotal 16 .or buffer
    (BV.binaryTotal 16 .shl (BV.norm 16 value) valid)

def effect (state : Globals) (statePtr value length : Int) : Globals :=
  let valid := BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr))
  let combined := merged (PutByte.cell state (BiWindup.biBufAddr statePtr)) value valid
  let buffered := PutByte.setCell state (BiWindup.biBufAddr statePtr) combined
  if spills valid length then
    let emitted := PutShort.effect buffered statePtr combined
    let remainder := BV.binaryTotal 16 .lshr (BV.norm 16 value)
      (BV.binaryTotal 32 .sub 16 valid)
    let withRemainder := PutByte.setCell emitted (BiWindup.biBufAddr statePtr) remainder
    PutByte.setCell withRemainder (BiWindup.biValidAddr statePtr)
      (BV.binaryTotal 32 .add valid (BV.binaryTotal 32 .sub length 16))
  else
    PutByte.setCell buffered (BiWindup.biValidAddr statePtr)
      (BV.binaryTotal 32 .add valid length)

def Ready (state : Globals) (statePtr value length : Int) : Prop :=
  PutByte.ValidRead state (BiWindup.biBufAddr statePtr) 1 ∧
    PutByte.ValidRead state (BiWindup.biValidAddr statePtr) 1 ∧
    let valid := BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr))
    let combined := merged (PutByte.cell state (BiWindup.biBufAddr statePtr)) value valid
    let buffered := PutByte.setCell state (BiWindup.biBufAddr statePtr) combined
    PutByte.ValidWrite state (BiWindup.biBufAddr statePtr) 1 ∧
      PutByte.ValidWrite state (BiWindup.biValidAddr statePtr) 1 ∧
      (spills valid length = true →
        PutShort.Ready buffered statePtr combined)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendBits
end
