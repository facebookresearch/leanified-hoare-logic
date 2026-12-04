-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendTree

/-!
# `send_all_trees`: definitions

The definitions filed under `SendAllTrees` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/SendAllTrees.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendAllTrees
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def sendRanks (statePtr : Int) : Nat -> Nat -> Globals -> Globals
  | 0, _, state => state
  | remaining + 1, rank, state =>
      let symbol := PutByte.cell state (StaticMemory.orderAddr + Int.ofNat rank)
      let length := GenBitlen.treeRawLength state
        (statePtr + DeflateState.blTree) symbol
      sendRanks statePtr remaining (rank + 1)
        (SendBits.effect state statePtr length 3)

def RanksReady (statePtr : Int) : Nat -> Nat -> Globals -> Prop
  | 0, _, _ => True
  | remaining + 1, rank, state =>
      RegionValid state (StaticMemory.orderAddr + Int.ofNat rank) 1 ∧
        let symbol := PutByte.cell state (StaticMemory.orderAddr + Int.ofNat rank)
        RegionValid state
          (GenBitlen.treeAddress (statePtr + DeflateState.blTree) symbol 1) 1 ∧
          let length := GenBitlen.treeRawLength state
            (statePtr + DeflateState.blTree) symbol
          SendBits.Ready state statePtr length 3 ∧
            RanksReady statePtr remaining (rank + 1)
              (SendBits.effect state statePtr length 3)

def effect (state : Globals) (statePtr lcodes dcodes blcodes : Int) : Globals :=
  let lcount := SendBits.effect state statePtr (lcodes - 257) 5
  let dcount := SendBits.effect lcount statePtr (dcodes - 1) 5
  let bcount := SendBits.effect dcount statePtr (blcodes - 4) 4
  let ranks := sendRanks statePtr blcodes.toNat 0 bcount
  let literals := SendTree.effect ranks statePtr
    (statePtr + DeflateState.dynLtree) (lcodes - 1)
  SendTree.effect literals statePtr
    (statePtr + DeflateState.dynDtree) (dcodes - 1)

def Ready (state : Globals) (statePtr lcodes dcodes blcodes : Int) : Prop :=
  257 <= lcodes ∧ lcodes <= 286 ∧
    1 <= dcodes ∧ dcodes <= 30 ∧
    4 <= blcodes ∧ blcodes <= 19 ∧
    SendBits.Ready state statePtr (lcodes - 257) 5 ∧
    let lcount := SendBits.effect state statePtr (lcodes - 257) 5
    SendBits.Ready lcount statePtr (dcodes - 1) 5 ∧
      let dcount := SendBits.effect lcount statePtr (dcodes - 1) 5
      SendBits.Ready dcount statePtr (blcodes - 4) 4 ∧
        let bcount := SendBits.effect dcount statePtr (blcodes - 4) 4
        RanksReady statePtr blcodes.toNat 0 bcount ∧
          let ranks := sendRanks statePtr blcodes.toNat 0 bcount
          SendTree.Ready ranks statePtr
            (statePtr + DeflateState.dynLtree) (lcodes - 1) ∧
            let literals := SendTree.effect ranks statePtr
              (statePtr + DeflateState.dynLtree) (lcodes - 1)
            SendTree.Ready literals statePtr
              (statePtr + DeflateState.dynDtree) (dcodes - 1)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendAllTrees
end
