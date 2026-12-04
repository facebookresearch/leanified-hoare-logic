-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Zmemzero

/-!
# `lm_init`: definitions

The definitions filed under `LmInit` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/LmInit.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LmInit
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def initializedPrefix (state : Globals) (statePtr : Int) : Globals × Int × Int :=
  let windowSize := BV.binaryTotal 64 .mul 2
    (PutByte.cell state (statePtr + DeflateState.wSize))
  let withWindowSize := PutByte.setCell state (statePtr + DeflateState.windowSize)
    windowSize
  let lastHead := PutByte.cell withWindowSize (statePtr + DeflateState.head)
  let lastHashSize := PutByte.cell withWindowSize (statePtr + DeflateState.hashSize)
  let withLast := PutByte.setCell withWindowSize (lastHead + lastHashSize - 1) 0
  let zeroHead := PutByte.cell withLast (statePtr + DeflateState.head)
  let zeroLength := BV.binaryTotal 32 .sub
    (PutByte.cell withLast (statePtr + DeflateState.hashSize)) 1
  (Zmemzero.withMemory withLast
      (Zmemzero.zeroMemory (memory withLast) zeroHead zeroLength),
    zeroHead, zeroLength)

def effect (state : Globals) (statePtr : Int) : Globals :=
  let initialized := initializedPrefix state statePtr
  let zeroed := initialized.1
  let level := PutByte.cell zeroed (statePtr + DeflateState.level)
  let good := PutByte.setCell zeroed (statePtr + DeflateState.goodMatch)
    (BV.norm 32 (PutByte.cell zeroed (StaticMemory.configGoodAddr + level)))
  let lazy := PutByte.setCell good (statePtr + DeflateState.maxLazyMatch)
    (BV.norm 32 (PutByte.cell good (StaticMemory.configLazyAddr + level)))
  let nice := PutByte.setCell lazy (statePtr + DeflateState.niceMatch)
    (PutByte.cell lazy (StaticMemory.configNiceAddr + level))
  let chain := PutByte.setCell nice (statePtr + DeflateState.maxChainLength)
    (BV.norm 32 (PutByte.cell nice (StaticMemory.configChainAddr + level)))
  let strstart := PutByte.setCell chain (statePtr + DeflateState.strstart) 0
  let blockStart := PutByte.setCell strstart (statePtr + DeflateState.blockStart) 0
  let lookahead := PutByte.setCell blockStart (statePtr + DeflateState.lookahead) 0
  let insert := PutByte.setCell lookahead (statePtr + DeflateState.insert) 0
  let matchLength := PutByte.setCell insert (statePtr + DeflateState.matchLength) 2
  let prevLength := PutByte.setCell matchLength (statePtr + DeflateState.prevLength) 2
  let matchAvailable := PutByte.setCell prevLength
    (statePtr + DeflateState.matchAvailable) 0
  PutByte.setCell matchAvailable (statePtr + DeflateState.insH) 0

def Ready (state : Globals) (statePtr : Int) : Prop :=
  PutByte.ValidRead state statePtr DeflateState.size ∧
    let windowSize := BV.binaryTotal 64 .mul 2
      (PutByte.cell state (statePtr + DeflateState.wSize))
    let withWindowSize := PutByte.setCell state (statePtr + DeflateState.windowSize)
      windowSize
    let lastHead := PutByte.cell withWindowSize (statePtr + DeflateState.head)
    let lastHashSize := PutByte.cell withWindowSize (statePtr + DeflateState.hashSize)
    PutByte.ValidWrite withWindowSize (lastHead + lastHashSize - 1) 1 ∧
      let withLast :=
        PutByte.setCell withWindowSize (lastHead + lastHashSize - 1) 0
      let zeroHead := PutByte.cell withLast (statePtr + DeflateState.head)
      let zeroLength := BV.binaryTotal 32 .sub
        (PutByte.cell withLast (statePtr + DeflateState.hashSize)) 1
      Zmemzero.UInt32 zeroLength ∧
        PutByte.ValidWrite withLast zeroHead zeroLength ∧
        let zeroed := Zmemzero.withMemory withLast
          (Zmemzero.zeroMemory (memory withLast) zeroHead zeroLength)
        let level := PutByte.cell zeroed (statePtr + DeflateState.level)
        PutByte.ValidRead zeroed (StaticMemory.configGoodAddr + level) 1 ∧
          let good := PutByte.setCell zeroed (statePtr + DeflateState.goodMatch)
            (BV.norm 32
              (PutByte.cell zeroed (StaticMemory.configGoodAddr + level)))
          PutByte.ValidRead good (StaticMemory.configLazyAddr + level) 1 ∧
            let lazy := PutByte.setCell good (statePtr + DeflateState.maxLazyMatch)
              (BV.norm 32 (PutByte.cell good (StaticMemory.configLazyAddr + level)))
            PutByte.ValidRead lazy (StaticMemory.configNiceAddr + level) 1 ∧
              let nice := PutByte.setCell lazy (statePtr + DeflateState.niceMatch)
                (PutByte.cell lazy (StaticMemory.configNiceAddr + level))
              PutByte.ValidRead nice (StaticMemory.configChainAddr + level) 1
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LmInit
end
