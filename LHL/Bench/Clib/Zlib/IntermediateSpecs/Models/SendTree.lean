-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.ScanTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendCode

/-!
# `send_tree`: definitions

The definitions filed under `SendTree` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/SendTree.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def repeatCodeEffect (statePtr symbol tree : Int) : Nat -> Globals -> Globals
  | 0, state => state
  | count + 1, state =>
      repeatCodeEffect statePtr symbol tree count
        (SendCode.effect state statePtr symbol tree)

def RepeatCodeReady (statePtr symbol tree : Int) : Nat -> Globals -> Prop
  | 0, _ => True
  | count + 1, state =>
      SendCode.Ready state statePtr symbol tree ∧
        RepeatCodeReady statePtr symbol tree count
          (SendCode.effect state statePtr symbol tree)

def sendRunEffect
    (state : Globals) (statePtr previous current count minCount : Int) : Globals :=
  let blTree := statePtr + DeflateState.blTree
  if count < minCount then
    repeatCodeEffect statePtr current blTree count.toNat state
  else if current ≠ 0 then
    let explicit :=
      if current ≠ previous then SendCode.effect state statePtr current blTree
      else state
    let remaining := if current ≠ previous then count - 1 else count
    let repeated := SendCode.effect explicit statePtr 16 blTree
    SendBits.effect repeated statePtr (remaining - 3) 2
  else if count <= 10 then
    let repeated := SendCode.effect state statePtr 17 blTree
    SendBits.effect repeated statePtr (count - 3) 3
  else
    let repeated := SendCode.effect state statePtr 18 blTree
    SendBits.effect repeated statePtr (count - 11) 7

def SendRunReady
    (state : Globals) (statePtr previous current count minCount : Int) : Prop :=
  0 <= count ∧
    let blTree := statePtr + DeflateState.blTree
    if count < minCount then
      RepeatCodeReady statePtr current blTree count.toNat state
    else if current ≠ 0 then
      let explicitReady := current = previous ∨
        SendCode.Ready state statePtr current blTree
      let explicit :=
        if current ≠ previous then SendCode.effect state statePtr current blTree
        else state
      let remaining := if current ≠ previous then count - 1 else count
      explicitReady ∧ SendCode.Ready explicit statePtr 16 blTree ∧
        SendBits.Ready (SendCode.effect explicit statePtr 16 blTree)
          statePtr (remaining - 3) 2
    else if count <= 10 then
      SendCode.Ready state statePtr 17 blTree ∧
        SendBits.Ready (SendCode.effect state statePtr 17 blTree)
          statePtr (count - 3) 3
    else
      SendCode.Ready state statePtr 18 blTree ∧
        SendBits.Ready (SendCode.effect state statePtr 18 blTree)
          statePtr (count - 11) 7

def loop (statePtr tree : Int) :
    Nat -> Nat -> Int -> Int -> Int -> Int -> Int -> Globals -> Globals
  | 0, _, _, _, _, _, _, state => state
  | remaining + 1, n, previous, next, count, maxCount, minCount, state =>
      let current := next
      let following := GenBitlen.treeLength state tree (Int.ofNat n + 1)
      let nextCount := count + 1
      if nextCount < maxCount ∧ current = following then
        loop statePtr tree remaining (n + 1) previous following
          nextCount maxCount minCount state
      else
        let emitted := sendRunEffect state statePtr previous current
          nextCount minCount
        let bounds := ScanTree.repeatBounds current following
        loop statePtr tree remaining (n + 1) current following 0
          bounds.1 bounds.2 emitted

def LoopReady (statePtr tree : Int) :
    Nat -> Nat -> Int -> Int -> Int -> Int -> Int -> Globals -> Prop
  | 0, _, _, _, _, _, _, _ => True
  | remaining + 1, n, previous, next, count, maxCount, minCount, state =>
      let current := next
      let following := GenBitlen.treeLength state tree (Int.ofNat n + 1)
      let nextCount := count + 1
      if nextCount < maxCount ∧ current = following then
        LoopReady statePtr tree remaining (n + 1) previous following
          nextCount maxCount minCount state
      else
        SendRunReady state statePtr previous current nextCount minCount ∧
          let emitted := sendRunEffect state statePtr previous current
            nextCount minCount
          let bounds := ScanTree.repeatBounds current following
          LoopReady statePtr tree remaining (n + 1) current following 0
            bounds.1 bounds.2 emitted

def effect (state : Globals) (statePtr tree maxCode : Int) : Globals :=
  let next := GenBitlen.treeLength state tree 0
  let bounds := if next = 0 then (138, 3) else (7, 4)
  loop statePtr tree (maxCode.toNat + 1) 0 (-1) next 0
    bounds.1 bounds.2 state

def Ready (state : Globals) (statePtr tree maxCode : Int) : Prop :=
  0 <= maxCode ∧ maxCode <= 285 ∧
    RegionValid state tree ((maxCode + 2) * DeflateState.ctDataCells) ∧
    GenBitlen.treeLength state tree (maxCode + 1) = 65535 ∧
    let next := GenBitlen.treeLength state tree 0
    let bounds := if next = 0 then (138, 3) else (7, 4)
    LoopReady statePtr tree (maxCode.toNat + 1) 0 (-1) next 0
      bounds.1 bounds.2 state
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendTree
end
