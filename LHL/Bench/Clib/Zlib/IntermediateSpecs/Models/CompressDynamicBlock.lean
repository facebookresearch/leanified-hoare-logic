-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceBase
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthBase
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendCode

/-!
# `compress_dynamic_block`: definitions

The definitions filed under `CompressDynamicBlock` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/CompressDynamicBlock.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressDynamicBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def symbolBuffer (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (statePtr + DeflateState.symBuf)

def symbolDistance (state : Globals) (statePtr index : Int) : Int :=
  let base := symbolBuffer state statePtr + index
  BV.binaryTotal 32 .add (BV.norm 8 (PutByte.cell state base))
    (BV.binaryTotal 32 .shl (BV.norm 8 (PutByte.cell state (base + 1))) 8)

def symbolLiteral (state : Globals) (statePtr index : Int) : Int :=
  BV.norm 8 (PutByte.cell state (symbolBuffer state statePtr + index + 2))

def emitLength (state : Globals) (statePtr literal literalTree : Int) : Globals :=
  let code := LengthCode.value literal
  let coded := SendCode.effect state statePtr
    (code + 257) literalTree
  let extra := LengthExtra.value code
  if extra ≠ 0 then
    SendBits.effect coded statePtr
      (literal - LengthBase.value code) extra
  else coded

def EmitLengthReady
    (state : Globals) (statePtr literal literalTree : Int) : Prop :=
  let code := LengthCode.value literal
  SendCode.Ready state statePtr (code + 257) literalTree ∧
    let coded := SendCode.effect state statePtr
      (code + 257) literalTree
    let extra := LengthExtra.value code
    (extra = 0 ∨ SendBits.Ready coded statePtr
      (literal - LengthBase.value code) extra)

def emitDistance
    (state : Globals) (statePtr distance distanceTree : Int) : Globals :=
  let adjusted := BV.binaryTotal 32 .sub distance 1
  let code := DistanceCode.value adjusted
  let coded := SendCode.effect state statePtr code distanceTree
  let extra := DistanceExtra.value code
  if extra ≠ 0 then
    SendBits.effect coded statePtr
      (adjusted - DistanceBase.value code) extra
  else coded

def EmitDistanceReady
    (state : Globals) (statePtr distance distanceTree : Int) : Prop :=
  let adjusted := BV.binaryTotal 32 .sub distance 1
  let code := DistanceCode.value adjusted
  SendCode.Ready state statePtr code distanceTree ∧
    let coded := SendCode.effect state statePtr code distanceTree
    let extra := DistanceExtra.value code
    (extra = 0 ∨ SendBits.Ready coded statePtr
      (adjusted - DistanceBase.value code) extra)

def emitSymbol (state : Globals) (statePtr literalTree distanceTree index : Int) :
    Globals :=
  let distance := symbolDistance state statePtr index
  let literal := symbolLiteral state statePtr index
  if distance = 0 then
    SendCode.effect state statePtr literal literalTree
  else
    emitDistance (emitLength state statePtr literal literalTree)
      statePtr distance distanceTree

def EmitSymbolReady
    (state : Globals) (statePtr literalTree distanceTree index : Int) : Prop :=
  let base := symbolBuffer state statePtr + index
  RegionValid state base 3 ∧
    let distance := symbolDistance state statePtr index
    let literal := symbolLiteral state statePtr index
    if distance = 0 then
      SendCode.Ready state statePtr literal literalTree
    else
      EmitLengthReady state statePtr literal literalTree ∧
        EmitDistanceReady (emitLength state statePtr literal literalTree)
          statePtr distance distanceTree

def symbols (statePtr literalTree distanceTree : Int) :
    Nat -> Int -> Globals -> Globals
  | 0, _, state => state
  | count + 1, index, state =>
      symbols statePtr literalTree distanceTree count (index + 3)
        (emitSymbol state statePtr literalTree distanceTree index)

def SymbolsReady (statePtr literalTree distanceTree : Int) :
    Nat -> Int -> Globals -> Prop
  | 0, _, _ => True
  | count + 1, index, state =>
      EmitSymbolReady state statePtr literalTree distanceTree index ∧
        let next := emitSymbol state statePtr literalTree distanceTree index
        PutByte.cell next (statePtr + DeflateState.symNext) =
            PutByte.cell state (statePtr + DeflateState.symNext) ∧
          SymbolsReady statePtr literalTree distanceTree count (index + 3) next

def effect (state : Globals) (statePtr literalTree distanceTree : Int) : Globals :=
  let symbolBytes := PutByte.cell state (statePtr + DeflateState.symNext)
  let encoded := symbols statePtr literalTree distanceTree
    (symbolBytes.toNat / 3) 0 state
  SendCode.effect encoded statePtr 256 literalTree

def Ready (state : Globals) (statePtr literalTree distanceTree : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧
    let symbolBytes := PutByte.cell state (statePtr + DeflateState.symNext)
    0 <= symbolBytes ∧ symbolBytes < 4294967296 ∧ symbolBytes % 3 = 0 ∧
      RegionValid state (symbolBuffer state statePtr) symbolBytes ∧
      SymbolsReady statePtr literalTree distanceTree
        (symbolBytes.toNat / 3) 0 state ∧
      let encoded := symbols statePtr literalTree distanceTree
        (symbolBytes.toNat / 3) 0 state
      SendCode.Ready encoded statePtr 256 literalTree
end LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressDynamicBlock
end
