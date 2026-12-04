-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BuildTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenCodes
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.ScanTree

/-!
# `build_bl_tree`: definitions

The definitions filed under `BuildBlTree` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/BuildBlTree.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildBlTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Callers such as `build_bl_tree` update `opt_len` after the
tree has been built while preserving this structural code image. -/
def EmissionTreeReady
    (before after : Globals) (tree desc elems maxLength : Int) : Prop :=
  BuildTree.RawLengthsNormalized after tree elems ∧
    let maxCode := PutByte.cell after (desc + 1)
    1 ≤ maxCode ∧ maxCode < elems ∧
      GenBitlen.ActiveLengthsBounded before after tree maxCode maxLength ∧
      GenCodes.CodesFitLengths after tree maxCode ∧
      GenCodes.PrefixFreeCodes after tree maxCode ∧
      BuildTree.ActiveLeavesCovered before after tree desc elems
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildBlTree
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildBlTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def Ready (state : Globals) (statePtr : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧
    let literalMax := PutByte.cell state (statePtr + DeflateState.lDesc + 1)
    ScanTree.Ready state statePtr
      (statePtr + DeflateState.dynLtree) literalMax ∧
      let afterLiteral := ScanTree.effect state statePtr
        (statePtr + DeflateState.dynLtree) literalMax
      let distanceMax := PutByte.cell afterLiteral (statePtr + DeflateState.dDesc + 1)
      ScanTree.Ready afterLiteral statePtr
        (statePtr + DeflateState.dynDtree) distanceMax ∧
        let afterDistance := ScanTree.effect afterLiteral statePtr
          (statePtr + DeflateState.dynDtree) distanceMax
        BuildTree.Ready afterDistance statePtr
          (statePtr + DeflateState.blTree) (statePtr + DeflateState.blDesc)
          19 0 7 0 0

/-- The state immediately before `build_bl_tree` invokes `build_tree`, after
the literal- and distance-tree run scanners have populated `bl_tree`. -/
def afterScans (state : Globals) (statePtr : Int) : Globals :=
  let literalMax := PutByte.cell state (statePtr + DeflateState.lDesc + 1)
  let afterLiteral := ScanTree.effect state statePtr
    (statePtr + DeflateState.dynLtree) literalMax
  let distanceMax := PutByte.cell afterLiteral (statePtr + DeflateState.dDesc + 1)
  ScanTree.effect afterLiteral statePtr
    (statePtr + DeflateState.dynDtree) distanceMax

/-- At least one ordinary (non-repeat) bit-length symbol is active after the
two canonical scans.  Stating the property on the scan image also records that
the bit-length frequency increment did not wrap. -/
def LiteralScanHasNonzero (state : Globals) (statePtr : Int) : Prop :=
  ∃ symbol, 1 ≤ symbol ∧ symbol ≤ 15 ∧
    GenBitlen.activeNode (afterScans state statePtr)
      (statePtr + DeflateState.blTree) symbol

/-- Number of bits represented by the two run scans once the bit-length tree
has been built.  Frequencies come from `afterScans`; lengths come from the
final bit-length tree. -/
def EncodedTreeBits (before after : Globals) (statePtr : Int) : Int :=
  GenBitlen.TreeOptBits (afterScans before statePtr) after
    (statePtr + DeflateState.blTree)
    (PutByte.cell after (statePtr + DeflateState.blDesc + 1)) 0

/-- Exact modulo-64 dynamic-tree cost published by `build_bl_tree`, including
the 5+5+4 count fields and the three-bit length for every published rank. -/
def CostAccounting (before after : Globals) (statePtr result : Int) : Prop :=
  PutByte.cell after (statePtr + DeflateState.optLen) =
    BV.norm 64
      (BV.norm 64 (PutByte.cell before (statePtr + DeflateState.optLen) +
        EncodedTreeBits before after statePtr) + 3 * (result + 1) + 14)

def HighestBitLengthRank (state : Globals) (statePtr rank : Int) : Prop :=
  2 ≤ rank ∧ rank ≤ 18 ∧
    (∀ higher, rank < higher → higher ≤ 18 →
      let symbol := PutByte.cell state (StaticMemory.orderAddr + higher)
      GenBitlen.treeLength state (statePtr + DeflateState.blTree) symbol = 0) ∧
    (rank = 2 ∨
      let symbol := PutByte.cell state (StaticMemory.orderAddr + rank)
      GenBitlen.treeLength state (statePtr + DeflateState.blTree) symbol ≠ 0)

/-- Complete memory footprint of `build_bl_tree`: the two preliminary scans
may update the literal, distance, and bit-length trees, while the final
`build_tree` call may additionally use its declared descriptor and workspace
cells.  Stream, pending, symbol-buffer, and unrelated state cells are outside
this footprint. -/
def MayWrite (before : Globals) (statePtr address : Int) : Prop :=
  GenBitlen.InRegion address (statePtr + DeflateState.dynLtree)
      DeflateState.dynLtreeCells ∨
    GenBitlen.InRegion address (statePtr + DeflateState.dynDtree)
      DeflateState.dynDtreeCells ∨
    BuildTree.MayWrite before statePtr
      (statePtr + DeflateState.blTree) (statePtr + DeflateState.blDesc)
      19 0 address

/-- `build_bl_tree` scans the literal and distance trees but never changes
their raw code lengths.  -/
def DynamicTreeRawLengthsPreserved
    (before after : Globals) (statePtr : Int) : Prop :=
  (∀ node, 0 ≤ node → node < 287 →
      GenBitlen.treeRawLength after (statePtr + DeflateState.dynLtree) node =
        GenBitlen.treeRawLength (afterScans before statePtr)
          (statePtr + DeflateState.dynLtree) node) ∧
    (∀ node, 0 ≤ node → node < 31 →
      GenBitlen.treeRawLength after (statePtr + DeflateState.dynDtree) node =
        GenBitlen.treeRawLength (afterScans before statePtr)
          (statePtr + DeflateState.dynDtree) node)

/-- `build_bl_tree` scans the two dynamic trees but never changes their code
cells.  This is kept separate from `DynamicTreeRawLengthsPreserved`: -/
def DynamicTreeCodesPreserved
    (before after : Globals) (statePtr : Int) : Prop :=
  (∀ node, 0 ≤ node → node < 287 →
      GenCodes.treeCode after (statePtr + DeflateState.dynLtree) node =
        GenCodes.treeCode before (statePtr + DeflateState.dynLtree) node) ∧
    (∀ node, 0 ≤ node → node < 31 →
      GenCodes.treeCode after (statePtr + DeflateState.dynDtree) node =
        GenCodes.treeCode before (statePtr + DeflateState.dynDtree) node)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildBlTree
end
