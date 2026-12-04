-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `insert_string`: definitions

The definitions filed under `InsertString` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/InsertString.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def hashValue (state : Globals) (statePtr stringIndex : Int) : Int :=
  let window := PutByte.cell state (statePtr + DeflateState.window)
  let nextByte := BV.norm 8 (PutByte.cell state (window + stringIndex + 2))
  let shifted := BV.binaryTotal 32 .shl
    (PutByte.cell state (statePtr + DeflateState.insH))
    (PutByte.cell state (statePtr + DeflateState.hashShift))
  let mixed := BV.binaryTotal 32 .xor shifted nextByte
  BV.binaryTotal 32 .and mixed
    (PutByte.cell state (statePtr + DeflateState.hashMask))

def afterHash (state : Globals) (statePtr stringIndex : Int) : Globals :=
  PutByte.setCell state (statePtr + DeflateState.insH)
    (hashValue state statePtr stringIndex)

def effect (state : Globals) (statePtr stringIndex : Int) : Int × Globals :=
  let hash := hashValue state statePtr stringIndex
  let withHash := afterHash state statePtr stringIndex
  let headBase := PutByte.cell withHash (statePtr + DeflateState.head)
  let previousHead := BV.norm 16 (PutByte.cell withHash (headBase + hash))
  let previousBase := PutByte.cell withHash (statePtr + DeflateState.prev)
  let previousIndex := BV.binaryTotal 32 .and stringIndex
    (PutByte.cell withHash (statePtr + DeflateState.wMask))
  let withPrevious := PutByte.setCell withHash (previousBase + previousIndex)
    (BV.norm 16 previousHead)
  let finalHeadBase := PutByte.cell withPrevious (statePtr + DeflateState.head)
  let finalHash := PutByte.cell withPrevious (statePtr + DeflateState.insH)
  let final := PutByte.setCell withPrevious (finalHeadBase + finalHash)
    (BV.norm 16 stringIndex)
  (previousHead, final)

def Ready (state : Globals) (statePtr stringIndex : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧
    let window := PutByte.cell state (statePtr + DeflateState.window)
    RegionValid state (window + stringIndex + 2) 1 ∧
      let hash := hashValue state statePtr stringIndex
      let withHash := afterHash state statePtr stringIndex
      let headBase := PutByte.cell withHash (statePtr + DeflateState.head)
      let previousHead := BV.norm 16 (PutByte.cell withHash (headBase + hash))
      let previousBase := PutByte.cell withHash (statePtr + DeflateState.prev)
      let previousIndex := BV.binaryTotal 32 .and stringIndex
        (PutByte.cell withHash (statePtr + DeflateState.wMask))
      let withPrevious := PutByte.setCell withHash (previousBase + previousIndex)
        (BV.norm 16 previousHead)
      let finalHeadBase := PutByte.cell withPrevious (statePtr + DeflateState.head)
      let finalHash := PutByte.cell withPrevious (statePtr + DeflateState.insH)
      RegionValid withHash (headBase + hash) 1 ∧
        RegionValid withHash (previousBase + previousIndex) 1 ∧
        RegionValid withPrevious (finalHeadBase + finalHash) 1
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InsertString
end
