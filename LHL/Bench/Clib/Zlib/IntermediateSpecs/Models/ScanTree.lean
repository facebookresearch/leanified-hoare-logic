-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `scan_tree`: definitions

The definitions filed under `ScanTree` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/ScanTree.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ScanTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def incrementBlFrequency
    (state : Globals) (statePtr symbol amount : Int) : Globals :=
  let address := statePtr + DeflateState.blTree +
    symbol * DeflateState.ctDataCells
  PutByte.setCell state address
    (BV.binaryTotal 16 .add (PutByte.cell state address) amount)

def tallyBitLengthRun (state : Globals)
    (statePtr prev current count minCount : Int) : Globals :=
  if count < minCount then incrementBlFrequency state statePtr current count
  else if current ≠ 0 then
    let explicit :=
      if current ≠ prev then incrementBlFrequency state statePtr current 1
      else state
    incrementBlFrequency explicit statePtr 16 1
  else if count <= 10 then incrementBlFrequency state statePtr 17 1
  else incrementBlFrequency state statePtr 18 1

def repeatBounds (current next : Int) : Int × Int :=
  if next = 0 then (138, 3)
  else if current = next then (6, 3)
  else (7, 4)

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
        let tallied := tallyBitLengthRun state statePtr previous current
          nextCount minCount
        let bounds := repeatBounds current following
        loop statePtr tree remaining (n + 1) current following 0
          bounds.1 bounds.2 tallied

def effect (state : Globals) (statePtr tree maxCode : Int) : Globals :=
  let next := GenBitlen.treeLength state tree 0
  let initialBounds := if next = 0 then (138, 3) else (7, 4)
  let sentinel := PutByte.setCell state (GenBitlen.treeAddress tree (maxCode + 1) 1) 65535
  loop statePtr tree (maxCode.toNat + 1) 0 (-1) next 0
    initialBounds.1 initialBounds.2 sentinel

def Ready (state : Globals) (statePtr tree maxCode : Int) : Prop :=
  0 <= maxCode ∧ maxCode <= 285 ∧
    RegionValid state tree ((maxCode + 2) * DeflateState.ctDataCells) ∧
    RegionValid state (statePtr + DeflateState.blTree)
      (19 * DeflateState.ctDataCells) ∧
    Disjoint tree ((maxCode + 2) * DeflateState.ctDataCells)
      (statePtr + DeflateState.blTree) (19 * DeflateState.ctDataCells) ∧
    forall node : Nat, node <= maxCode.toNat ->
      GenBitlen.treeLength state tree (Int.ofNat node) <= 15
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ScanTree
end
