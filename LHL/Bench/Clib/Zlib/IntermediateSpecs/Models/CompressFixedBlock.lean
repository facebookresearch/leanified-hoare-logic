-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiReverse
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceBase
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthBase
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.StaticLiteralBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.StaticLiteralCode

/-!
# `compress_fixed_block`: definitions

The definitions filed under `CompressFixedBlock` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/CompressFixedBlock.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressFixedBlock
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

def sendStaticSymbolEffect (state : Globals) (statePtr symbol : Int) : Globals :=
  SendBits.effect state statePtr (StaticLiteralCode.value symbol)
    (StaticLiteralBits.value symbol)

def SendStaticSymbolReady (state : Globals) (statePtr symbol : Int) : Prop :=
  SendBits.Ready state statePtr (StaticLiteralCode.value symbol)
    (StaticLiteralBits.value symbol)

def emitLength (state : Globals) (statePtr literal : Int) : Globals :=
  let code := LengthCode.value literal
  let coded := sendStaticSymbolEffect state statePtr
    (BV.binaryTotal 32 .add code 257)
  let extra := LengthExtra.value code
  if BV.relation 32 .eq extra 0 then coded
  else SendBits.effect coded statePtr
    (BV.binaryTotal 32 .sub literal (LengthBase.value code)) extra

def EmitLengthReady (state : Globals) (statePtr literal : Int) : Prop :=
  let code := LengthCode.value literal
  SendStaticSymbolReady state statePtr (BV.binaryTotal 32 .add code 257) ∧
    let coded := sendStaticSymbolEffect state statePtr
      (BV.binaryTotal 32 .add code 257)
    let extra := LengthExtra.value code
    (BV.relation 32 .eq extra 0 = true ∨ SendBits.Ready coded statePtr
      (BV.binaryTotal 32 .sub literal (LengthBase.value code)) extra)

def emitDistance (state : Globals) (statePtr distance : Int) : Globals :=
  let adjusted := BV.binaryTotal 32 .sub distance 1
  let code := DistanceCode.value adjusted
  let coded := SendBits.effect state statePtr (BiReverse.value code 5) 5
  let extra := DistanceExtra.value code
  if BV.relation 32 .eq extra 0 then coded
  else SendBits.effect coded statePtr
    (BV.binaryTotal 32 .sub adjusted (DistanceBase.value code)) extra

def EmitDistanceReady (state : Globals) (statePtr distance : Int) : Prop :=
  let adjusted := BV.binaryTotal 32 .sub distance 1
  let code := DistanceCode.value adjusted
  SendBits.Ready state statePtr (BiReverse.value code 5) 5 ∧
    let coded := SendBits.effect state statePtr (BiReverse.value code 5) 5
    let extra := DistanceExtra.value code
    (BV.relation 32 .eq extra 0 = true ∨ SendBits.Ready coded statePtr
      (BV.binaryTotal 32 .sub adjusted (DistanceBase.value code)) extra)

def emitSymbol (state : Globals) (statePtr index : Int) : Globals :=
  let distance := symbolDistance state statePtr index
  let literal := symbolLiteral state statePtr index
  if BV.relation 32 .eq distance 0 then
    sendStaticSymbolEffect state statePtr literal
  else
    emitDistance (emitLength state statePtr literal) statePtr distance

def EmitSymbolReady (state : Globals) (statePtr index : Int) : Prop :=
  let base := symbolBuffer state statePtr + index
  RegionValid state base 3 ∧
    let distance := symbolDistance state statePtr index
    let literal := symbolLiteral state statePtr index
    if BV.relation 32 .eq distance 0 then SendStaticSymbolReady state statePtr literal
    else EmitLengthReady state statePtr literal ∧
      EmitDistanceReady (emitLength state statePtr literal) statePtr distance

def symbols (statePtr : Int) : Nat -> Int -> Globals -> Globals
  | 0, _, state => state
  | count + 1, index, state =>
      symbols statePtr count (index + 3) (emitSymbol state statePtr index)

def SymbolsReady (statePtr : Int) : Nat -> Int -> Globals -> Prop
  | 0, _, _ => True
  | count + 1, index, state =>
      EmitSymbolReady state statePtr index ∧
        let next := emitSymbol state statePtr index
        PutByte.cell next (statePtr + DeflateState.symNext) =
            PutByte.cell state (statePtr + DeflateState.symNext) ∧
          SymbolsReady statePtr count (index + 3) next

def effect (state : Globals) (statePtr : Int) : Globals :=
  let symbolBytes := PutByte.cell state (statePtr + DeflateState.symNext)
  let encoded := symbols statePtr (symbolBytes.toNat / 3) 0 state
  sendStaticSymbolEffect encoded statePtr 256

def Ready (state : Globals) (statePtr : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧
    let symbolBytes := PutByte.cell state (statePtr + DeflateState.symNext)
    0 <= symbolBytes ∧ symbolBytes < 4294967296 ∧ symbolBytes % 3 = 0 ∧
      RegionValid state (symbolBuffer state statePtr) symbolBytes ∧
      SymbolsReady statePtr (symbolBytes.toNat / 3) 0 state ∧
      SendStaticSymbolReady
        (symbols statePtr (symbolBytes.toNat / 3) 0 state) statePtr 256
end LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressFixedBlock
end
