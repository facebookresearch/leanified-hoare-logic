-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `pqdownheap`: definitions

The definitions filed under `PqDownHeap` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/PqDownHeap.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PqDownHeap
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def treeAddress (tree node offset : Int) : Int :=
  tree + node * DeflateState.ctDataCells + offset

def heapAddress (statePtr index : Int) : Int :=
  statePtr + DeflateState.heap + index

def depthAddress (statePtr node : Int) : Int :=
  statePtr + DeflateState.depth + node

def heapLength (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (statePtr + DeflateState.heapLen)

def heapNode (state : Globals) (statePtr index : Int) : Int :=
  PutByte.cell state (heapAddress statePtr index)

def heapPrefix (state : Globals) (statePtr : Int) : List Int :=
  (List.range (heapLength state statePtr).toNat).map fun offset =>
    heapNode state statePtr (Int.ofNat offset + 1)

def HeapSlot (statePtr length address : Int) : Prop :=
  ∃ index, 1 ≤ index ∧ index ≤ length ∧
    address = heapAddress statePtr index

def MemoryFrame (before after : Globals) : Prop :=
  before.vars = after.vars ∧
    (∀ name, name ≠ "mem" → after.arrs name = before.arrs name) ∧
    (memory after).length = (memory before).length

def UnchangedOutside
    (before after : Globals) (mayWrite : Int → Prop) : Prop :=
  MemoryFrame before after ∧
    ∀ address, 0 ≤ address → address.toNat < (memory before).length →
      ¬ mayWrite address → PutByte.cell after address = PutByte.cell before address

inductive Descendant (root : Int) : Int → Prop where
  | root : Descendant root root
  | left {parent : Int} :
      Descendant root parent → Descendant root (2 * parent)
  | right {parent : Int} :
      Descendant root parent → Descendant root (2 * parent + 1)

def smallerNode (state : Globals) (statePtr tree left right : Int) : Bool :=
  let leftFrequency := BV.norm 16 (PutByte.cell state (treeAddress tree left 0))
  let rightFrequency := BV.norm 16 (PutByte.cell state (treeAddress tree right 0))
  BV.relation 16 .ult leftFrequency rightFrequency ||
    (BV.relation 16 .eq leftFrequency rightFrequency &&
      BV.relation 8 .ule (PutByte.cell state (depthAddress statePtr left))
        (PutByte.cell state (depthAddress statePtr right)))

def ParentOrdered
    (state : Globals) (statePtr tree length parent : Int) : Prop :=
  let parentNode := heapNode state statePtr parent
  (2 * parent ≤ length →
      smallerNode state statePtr tree parentNode
        (heapNode state statePtr (2 * parent))) ∧
    (2 * parent + 1 ≤ length →
      smallerNode state statePtr tree parentNode
        (heapNode state statePtr (2 * parent + 1)))

/-- Every heap parent whose index is strictly greater than `threshold` is
ordered.  -/
def HeapOrderedAbove
    (state : Globals) (statePtr tree threshold : Int) : Prop :=
  let length := heapLength state statePtr
  ∀ parent, threshold < parent → 1 ≤ parent → parent ≤ length →
    ParentOrdered state statePtr tree length parent

def HeapOrderedFrom
    (state : Globals) (statePtr tree root : Int) : Prop :=
  let length := heapLength state statePtr
  ∀ parent, Descendant root parent → 1 ≤ parent → parent ≤ length →
    ParentOrdered state statePtr tree length parent

/-- The proper descendant subheaps are ordered; only `root` may violate the heap order. -/
def ChildrenOrdered
    (state : Globals) (statePtr tree root : Int) : Prop :=
  let length := heapLength state statePtr
  ∀ parent, Descendant root parent → parent ≠ root →
    1 ≤ parent → parent ≤ length →
      ParentOrdered state statePtr tree length parent

def KeyCellsSeparatedFromHeap
    (state : Globals) (statePtr tree : Int) : Prop :=
  let length := heapLength state statePtr
  ∀ node, node ∈ heapPrefix state statePtr →
    RegionValid state (treeAddress tree node 0) 1 ∧
    RegionValid state (depthAddress statePtr node) 1 ∧
    ¬ HeapSlot statePtr length (treeAddress tree node 0) ∧
    ¬ HeapSlot statePtr length (depthAddress statePtr node)

def loop (statePtr tree heapLength value : Int) :
    Nat -> Int -> Int -> Globals -> Int × Globals
  | 0, hole, _, state => (hole, state)
  | fuel + 1, hole, child, state =>
      if BV.relation 32 .ule child heapLength then
        let leftNode := PutByte.cell state (heapAddress statePtr child)
        let chosen :=
          if BV.relation 32 .ult child heapLength then
            let rightNode := PutByte.cell state
              (heapAddress statePtr (BV.binaryTotal 32 .add child 1))
            if smallerNode state statePtr tree rightNode leftNode then
              (BV.binaryTotal 32 .add child 1, rightNode)
            else (child, leftNode)
          else (child, leftNode)
        if smallerNode state statePtr tree value chosen.2 then (hole, state)
        else
          let moved := PutByte.setCell state (heapAddress statePtr hole) chosen.2
          loop statePtr tree heapLength value fuel chosen.1
            (BV.binaryTotal 32 .shl chosen.1 1) moved
      else (hole, state)

def effect (state : Globals) (statePtr tree k : Int) : Globals :=
  let value := PutByte.cell state (heapAddress statePtr k)
  let heapLength := PutByte.cell state (statePtr + DeflateState.heapLen)
  let result := loop statePtr tree heapLength value
    (heapLength.toNat + 1) k (BV.binaryTotal 32 .shl k 1) state
  PutByte.setCell result.2 (heapAddress statePtr result.1) value

def Ready (state : Globals) (statePtr tree k : Int) : Prop :=
  let length := heapLength state statePtr
  1 <= k ∧ k <= length ∧
    0 <= length ∧ length < DeflateState.heapCells ∧
    length < 4294967296 ∧
    RegionValid state (statePtr + DeflateState.heap)
      DeflateState.heapCells ∧
    RegionValid state (statePtr + DeflateState.depth)
      DeflateState.depthCells ∧
    RegionValid state tree
      (DeflateState.heapSize * DeflateState.ctDataCells) ∧
    (∀ i, 1 <= i → i <= length →
      let node := PutByte.cell state (heapAddress statePtr i)
      0 <= node ∧ node < DeflateState.heapSize) ∧
    ChildrenOrdered state statePtr tree k ∧
    KeyCellsSeparatedFromHeap state statePtr tree

def Result
    (before after : Globals) (statePtr tree k : Int) : Prop :=
  let length := heapLength before statePtr
  after = effect before statePtr tree k ∧
    UnchangedOutside before after (HeapSlot statePtr length) ∧
    heapLength after statePtr = length ∧
    (heapPrefix after statePtr).Perm (heapPrefix before statePtr) ∧
    HeapOrderedFrom after statePtr tree k ∧
    (HeapOrderedAbove before statePtr tree k →
      HeapOrderedAbove after statePtr tree (k - 1)) ∧
    (∀ node, node ∈ heapPrefix before statePtr →
      PutByte.cell after (treeAddress tree node 0) =
        PutByte.cell before (treeAddress tree node 0) ∧
      PutByte.cell after (depthAddress statePtr node) =
        PutByte.cell before (depthAddress statePtr node))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PqDownHeap
end
