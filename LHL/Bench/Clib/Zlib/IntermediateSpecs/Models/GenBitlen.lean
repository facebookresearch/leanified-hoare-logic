-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.StaticLiteralBits

/-!
# `gen_bitlen`: definitions

The definitions filed under `GenBitlen` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/GenBitlen.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.GenBitlen
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
/-- The monotone arena is ready for a direct call at its current `heap_top`. -/
def ArenaReady (state : Globals) : Prop :=
  MemoryReadyAt state (state.vars "heap_top")

/-- A caller-owned region below `heap_top`, hence disjoint from every temporary
allocation performed by zlib's arena. -/
def UserRegion (state : Globals) (base length : Int) : Prop :=
  RegionBefore state (state.vars "heap_top") base length
end LHL.Bench.Clib.Zlib.IntermediateSpecs.GenBitlen
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.GenBitlen
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def treeAddress (tree node offset : Int) : Int :=
  tree + node * DeflateState.ctDataCells + offset

def treeLength (state : Globals) (tree node : Int) : Int :=
  BV.norm 16 (PutByte.cell state (treeAddress tree node 1))

def treeRawLength (state : Globals) (tree node : Int) : Int :=
  PutByte.cell state (treeAddress tree node 1)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.GenBitlen
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.GenBitlen
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def MemoryFrame (before after : Globals) : Prop :=
  before.vars = after.vars ∧
    (∀ name, name ≠ "mem" → after.arrs name = before.arrs name) ∧
    (memory after).length = (memory before).length

def InRegion (address base length : Int) : Prop :=
  base ≤ address ∧ address < base + length

def UnchangedOutside
    (before after : Globals) (mayWrite : Int → Prop) : Prop :=
  MemoryFrame before after ∧
    ∀ address, 0 ≤ address → address.toNat < (memory before).length →
      ¬ mayWrite address → PutByte.cell after address = PutByte.cell before address

def StaticImagePreserved (before after : Globals) : Prop :=
  (memory before).take StaticMemory.image.length = StaticMemory.image ∧
    (memory after).take StaticMemory.image.length = StaticMemory.image

def activeNode (state : Globals) (tree node : Int) : Prop :=
  BV.norm 16 (PutByte.cell state (GenBitlen.treeAddress tree node 0)) ≠ 0

def activeNodeBool (state : Globals) (tree node : Int) : Bool :=
  !(BV.relation 16 .eq
    (BV.norm 16 (PutByte.cell state (GenBitlen.treeAddress tree node 0))) 0)

def nodeLength (state : Globals) (tree node : Int) : Nat :=
  (GenBitlen.treeLength state tree node).toNat

def lengthCount (state : Globals) (tree maxCode bits : Int) : Nat :=
  ((List.range (maxCode.toNat + 1)).filter fun node =>
    nodeLength state tree (Int.ofNat node) = bits.toNat).length

def LengthHistogram
    (state : Globals) (statePtr tree maxCode maxLength : Int) : Prop :=
  ∀ bits, 1 ≤ bits → bits ≤ maxLength →
    BV.norm 16 (PutByte.cell state (statePtr + DeflateState.blCount + bits)) =
      Int.ofNat (lengthCount state tree maxCode bits)

def HistogramMatches (state : Globals) (tree maxCode blCount : Int)
    (maximum : Nat) : Prop :=
  BV.norm 16 (PutByte.cell state blCount) = 0 ∧
    ∀ bits : Nat, 1 ≤ bits → bits ≤ maximum →
      BV.norm 16 (PutByte.cell state (blCount + Int.ofNat bits)) =
        Int.ofNat (lengthCount state tree maxCode (Int.ofNat bits))

def histogramKraftWeight (counts : Nat → Nat) (maximum : Nat) : Nat :=
  ((List.range maximum).map fun offset =>
    let bits := offset + 1
    counts bits * 2 ^ (maximum - bits)).sum

def kraftWeight (state : Globals) (tree maxCode : Int) (maximum : Nat) : Nat :=
  histogramKraftWeight
    (fun bits => lengthCount state tree maxCode (Int.ofNat bits)) maximum

def KraftCompatible (state : Globals) (tree maxCode blCount : Int) : Prop :=
  HistogramMatches state tree maxCode blCount 15 ∧
    (∀ node, 0 ≤ node → node ≤ maxCode →
      GenBitlen.treeLength state tree node ≤ 15) ∧
    kraftWeight state tree maxCode 15 = 2 ^ 15

def ActiveLengthsBounded (before after : Globals)
    (tree maxCode maxLength : Int) : Prop :=
  ∀ node, 0 ≤ node → node ≤ maxCode → activeNode before tree node →
    1 ≤ GenBitlen.treeLength after tree node ∧
      GenBitlen.treeLength after tree node ≤ maxLength

def RawFrequenciesNormalized (state : Globals) (tree maxCode : Int) : Prop :=
  ∀ node, 0 ≤ node → node ≤ maxCode →
    PutByte.cell state (GenBitlen.treeAddress tree node 0) =
      BV.norm 16 (PutByte.cell state (GenBitlen.treeAddress tree node 0))

def extraBitsForKind (kind node : Int) : Int :=
  if kind = 1 then
    if 257 ≤ node then LengthExtra.value (node - 257) else 0
  else if kind = 2 then
    DistanceExtra.value node
  else if node = 16 then 2
  else if node = 17 then 3
  else if node = 18 then 7
  else 0

def staticBitsForKind (kind node : Int) : Int :=
  if kind = 1 then StaticLiteralBits.value node else 5

def TreeOptBits (before after : Globals) (tree maxCode kind : Int) : Int :=
  ((List.range (maxCode.toNat + 1)).map fun index =>
    let node := Int.ofNat index
    BV.norm 16 (PutByte.cell before (GenBitlen.treeAddress tree node 0)) *
      (GenBitlen.treeLength after tree node + extraBitsForKind kind node)).sum

def TreeStaticBits (before : Globals) (tree maxCode kind : Int) : Int :=
  ((List.range (maxCode.toNat + 1)).map fun index =>
    let node := Int.ofNat index
    BV.norm 16 (PutByte.cell before (GenBitlen.treeAddress tree node 0)) *
      (staticBitsForKind kind node + extraBitsForKind kind node)).sum

/-- Exact modulo-64 accounting performed by `gen_bitlen`.  -/
def CostAccounting (before after : Globals)
    (statePtr tree maxCode kind hasStatic : Int) : Prop :=
  PutByte.cell after (statePtr + DeflateState.optLen) =
      BV.norm 64 (PutByte.cell before (statePtr + DeflateState.optLen) +
        TreeOptBits before after tree maxCode kind) ∧
    (hasStatic = 0 →
      PutByte.cell after (statePtr + DeflateState.staticLen) =
        PutByte.cell before (statePtr + DeflateState.staticLen)) ∧
    (hasStatic ≠ 0 →
      PutByte.cell after (statePtr + DeflateState.staticLen) =
        BV.norm 64 (PutByte.cell before (statePtr + DeflateState.staticLen) +
          TreeStaticBits before tree maxCode kind))

def heapAddress (statePtr index : Int) : Int :=
  statePtr + DeflateState.heap + index

def heapNode (state : Globals) (statePtr index : Int) : Int :=
  PutByte.cell state (heapAddress statePtr index)

def treeParent (state : Globals) (tree node : Int) : Int :=
  BV.norm 16 (PutByte.cell state (GenBitlen.treeAddress tree node 1))

def activeLeaves (state : Globals) (tree maxCode : Int) : List Int :=
  (List.range (maxCode.toNat + 1)).map Int.ofNat |>.filter fun node =>
    activeNodeBool state tree node

def heapSuffix (state : Globals) (statePtr heapMax : Int) : List Int :=
  (List.range (DeflateState.heapSize - heapMax).toNat).map fun offset =>
    heapNode state statePtr (heapMax + Int.ofNat offset)

def nodeCapacity (kind : Int) : Int :=
  if kind = 1 then DeflateState.heapSize
  else if kind = 2 then 61
  else 39

def TreeForKind (statePtr tree kind : Int) : Prop :=
  (kind = 1 ∧ tree = statePtr + DeflateState.dynLtree) ∨
    (kind = 2 ∧ tree = statePtr + DeflateState.dynDtree) ∨
    (kind = 0 ∧ tree = statePtr + DeflateState.blTree)

def DescriptorKindReady
    (maxCode extraBase maxLength kind hasStatic : Int) : Prop :=
  (256 ≤ maxCode ∧ maxCode ≤ 285 ∧ extraBase = 257 ∧
      maxLength = 15 ∧ kind = 1 ∧ hasStatic = 1) ∨
    (1 ≤ maxCode ∧ maxCode ≤ 29 ∧ extraBase = 0 ∧
      maxLength = 15 ∧ kind = 2 ∧ hasStatic = 1) ∨
    (1 ≤ maxCode ∧ maxCode ≤ 18 ∧ extraBase = 0 ∧
      maxLength = 7 ∧ kind = 0 ∧ hasStatic = 0)

def WorkspaceSeparated
    (statePtr tree capacity : Int) : Prop :=
  PairwiseDisjoint
    [(tree, capacity * DeflateState.ctDataCells),
     (statePtr + DeflateState.blCount, DeflateState.blCountCells),
     (statePtr + DeflateState.heap, DeflateState.heapCells),
     (statePtr + DeflateState.heapMax, 1),
     (statePtr + DeflateState.optLen, 1),
     (statePtr + DeflateState.staticLen, 1)]

def ParentBeforeChild
    (state : Globals) (statePtr tree maxCode heapMax : Int) : Prop :=
  ∀ position, heapMax < position → position < DeflateState.heapSize →
    ∃ parentPosition,
      heapMax ≤ parentPosition ∧ parentPosition < position ∧
        maxCode < heapNode state statePtr parentPosition ∧
        treeParent state tree (heapNode state statePtr position) =
          heapNode state statePtr parentPosition

def childrenInSuffix (state : Globals) (statePtr tree heapMax parent : Int) :
    List Int :=
  let root := heapNode state statePtr heapMax
  (heapSuffix state statePtr heapMax).filter fun node =>
    !(BV.relation 32 .eq node root) &&
      BV.relation 32 .eq (treeParent state tree node) parent

def HuffmanTopologyReady
    (state : Globals) (statePtr tree maxCode capacity : Int) : Prop :=
  let heapMax := PutByte.cell state (statePtr + DeflateState.heapMax)
  let leaves := activeLeaves state tree maxCode
  let suffix := heapSuffix state statePtr heapMax
  let root := heapNode state statePtr heapMax
  2 ≤ leaves.length ∧
    0 ≤ heapMax ∧ heapMax < DeflateState.heapSize ∧
    DeflateState.heapSize - heapMax = 2 * Int.ofNat leaves.length - 1 ∧
    suffix.length = 2 * leaves.length - 1 ∧
    suffix.Nodup ∧
    0 ≤ maxCode ∧ maxCode < capacity ∧
    1 ≤ capacity ∧ capacity ≤ DeflateState.heapSize ∧
    maxCode < root ∧ root < capacity ∧
    (∀ node, node ∈ suffix → 0 ≤ node ∧ node < capacity) ∧
    (∀ node, 0 ≤ node → node ≤ maxCode →
      (node ∈ suffix ↔ activeNode state tree node)) ∧
    (∀ node, 0 ≤ node → node ≤ maxCode →
      ¬ activeNode state tree node → GenBitlen.treeLength state tree node = 0) ∧
    (suffix.filter fun node => maxCode < node).length = leaves.length - 1 ∧
    ParentBeforeChild state statePtr tree maxCode heapMax ∧
    (∀ parent, parent ∈ suffix → maxCode < parent →
      (childrenInSuffix state statePtr tree heapMax parent).length = 2) ∧
    RegionValid state statePtr DeflateState.size ∧
    RegionValid state tree (capacity * DeflateState.ctDataCells) ∧
    RegionValid state (statePtr + DeflateState.blCount)
      DeflateState.blCountCells ∧
    RegionValid state (statePtr + DeflateState.heap) DeflateState.heapCells ∧
    RegionValid state (statePtr + DeflateState.heapMax) 1 ∧
    RegionValid state (statePtr + DeflateState.depth) DeflateState.depthCells ∧
    RegionValid state (statePtr + DeflateState.optLen) 1 ∧
    RegionValid state (statePtr + DeflateState.staticLen) 1 ∧
    WorkspaceSeparated statePtr tree capacity

def ParentDepth (state : Globals) (tree root : Int) : Int → Nat → Prop
  | node, 0 => node = root
  | node, depth + 1 =>
      node ≠ root ∧ ParentDepth state tree root (treeParent state tree node) depth

def DepthAssignment (state : Globals) (statePtr tree : Int)
    (depthOf : Int → Nat) : Prop :=
  let heapMax := PutByte.cell state (statePtr + DeflateState.heapMax)
  let root := heapNode state statePtr heapMax
  depthOf root = 0 ∧
    ∀ node, node ∈ heapSuffix state statePtr heapMax →
      ParentDepth state tree root node (depthOf node) ∧
        (node = root ∨ 1 ≤ depthOf node)

def cappedLength (depth maxLength : Nat) : Nat :=
  min depth maxLength

def initialHistogram (state : Globals) (tree maxCode : Int)
    (depthOf : Int → Nat) (maxLength : Nat) : Nat → Nat :=
  fun bits =>
    ((activeLeaves state tree maxCode).filter fun node =>
      cappedLength (depthOf node) maxLength = bits).length

def initialOverflow (state : Globals) (statePtr : Int)
    (depthOf : Int → Nat) (maxLength : Nat) : Nat :=
  let heapMax := PutByte.cell state (statePtr + DeflateState.heapMax)
  ((heapSuffix state statePtr heapMax).filter fun node =>
    maxLength < depthOf node).length

def rebalanceHistogram
    (counts : Nat → Nat) (bits maxLength : Nat) : Nat → Nat :=
  let afterLower := fun index =>
    if index = bits then counts bits - 1 else counts index
  let afterUpper := fun index =>
    if index = bits + 1 then afterLower (bits + 1) + 2
    else afterLower index
  fun index =>
    if index = maxLength then afterUpper maxLength - 1
    else afterUpper index

def HistogramFitsU16 (counts : Nat → Nat) (maxLength : Nat) : Prop :=
  ∀ bits, bits ≤ maxLength → counts bits < 65536

inductive RebalanceSchedule (maxLength : Nat) :
    (Nat → Nat) → Nat → (Nat → Nat) → Prop where
  | done (counts : Nat → Nat)
      (fits : HistogramFitsU16 counts maxLength) :
      RebalanceSchedule maxLength counts 0 counts
  | step {counts final : Nat → Nat} {overflow bits : Nat}
      (overflowPair : 2 ≤ overflow)
      (fits : HistogramFitsU16 counts maxLength)
      (lowerBound : 1 ≤ bits)
      (upperBound : bits < maxLength)
      (lowerPresent : 0 < counts bits)
      (highestPresent : ∀ higher, bits < higher → higher < maxLength →
        counts higher = 0)
      (maximumPresent : 0 < counts maxLength)
      (tail : RebalanceSchedule maxLength
        (rebalanceHistogram counts bits maxLength) (overflow - 2) final) :
      RebalanceSchedule maxLength counts overflow final

def DescendingHistogramReady (counts : Nat → Nat) : Nat → Nat → Prop
  | 0, remaining => remaining = 0
  | bits + 1, remaining =>
      counts (bits + 1) ≤ remaining ∧
        DescendingHistogramReady counts bits (remaining - counts (bits + 1))

def RepairableHistogram (counts : Nat → Nat)
    (maxLength overflow leafCount : Nat) : Prop :=
  counts 0 = 0 ∧
    ∃ repaired,
      RebalanceSchedule maxLength counts overflow repaired ∧
        DescendingHistogramReady repaired maxLength leafCount ∧
        histogramKraftWeight repaired maxLength = 2 ^ maxLength

def InitialLengthsRepairable (state : Globals)
    (statePtr tree maxCode maxLength : Int) : Prop :=
  ∃ depthOf : Int → Nat,
    DepthAssignment state statePtr tree depthOf ∧
      let counts := initialHistogram state tree maxCode depthOf maxLength.toNat
      let overflow := initialOverflow state statePtr depthOf maxLength.toNat
      RepairableHistogram counts maxLength.toNat overflow
        (activeLeaves state tree maxCode).length

def Ready (state : Globals) (statePtr tree maxCode extraBase maxLength
    kind hasStatic : Int) : Prop :=
  DescriptorKindReady maxCode extraBase maxLength kind hasStatic ∧
    TreeForKind statePtr tree kind ∧
    ArenaReady state ∧
    UserRegion state statePtr DeflateState.size ∧
    HuffmanTopologyReady state statePtr tree maxCode (nodeCapacity kind) ∧
    InitialLengthsRepairable state statePtr tree maxCode maxLength

def MayWrite (before : Globals) (statePtr tree hasStatic address : Int) : Prop :=
  InRegion address (statePtr + DeflateState.blCount)
      DeflateState.blCountCells ∨
    address = statePtr + DeflateState.optLen ∨
    (hasStatic ≠ 0 ∧ address = statePtr + DeflateState.staticLen) ∨
    (∃ node, node ∈ heapSuffix before statePtr
        (PutByte.cell before (statePtr + DeflateState.heapMax)) ∧
      address = GenBitlen.treeAddress tree node 1)

def AllLengthsBounded
    (state : Globals) (tree maxCode maxLength : Int) : Prop :=
  ∀ node, 0 ≤ node → node ≤ maxCode →
    0 ≤ GenBitlen.treeLength state tree node ∧
      GenBitlen.treeLength state tree node ≤ maxLength

/-- Every write performed by `gen_bitlen` to a tree-length cell is a 16-bit
write.  Consequently, a raw length that was already a canonical 16-bit value
remains canonical.  The capacity bound makes this a reusable frame property
for all three tree kinds, including leaf cells above `maxCode`. -/
def PreservesNormalizedLengths
    (before after : Globals) (tree capacity : Int) : Prop :=
  ∀ node, 0 ≤ node → node < capacity →
    GenBitlen.treeRawLength before tree node =
        GenBitlen.treeLength before tree node →
      GenBitlen.treeRawLength after tree node =
        GenBitlen.treeLength after tree node

/-- `gen_bitlen` visits every node in the heap suffix and stores its computed
length through the 16-bit tree field.  This exposes the unconditional
normalization guarantee for precisely those nodes, independently of the
field's incoming raw representation. -/
def SuffixNormalized
    (before after : Globals) (statePtr tree : Int) : Prop :=
  let heapMax := PutByte.cell before (statePtr + DeflateState.heapMax)
  ∀ node, node ∈ heapSuffix before statePtr heapMax →
    GenBitlen.treeRawLength after tree node =
      GenBitlen.treeLength after tree node

def SuffixLeafLengthsMonotone (before after : Globals)
    (statePtr tree maxCode : Int) : Prop :=
  let heapMax := PutByte.cell before (statePtr + DeflateState.heapMax)
  let leaves := (heapSuffix before statePtr heapMax).filter fun node =>
    decide (node ≤ maxCode)
  leaves.Pairwise fun left right =>
    nodeLength after tree left ≤ nodeLength after tree right

/-- The concrete repaired histogram is exactly the multiset of active code
lengths written by the overflow pass. -/
def LengthsMatchCounts (after : Globals) (tree maxCode : Int)
    (maximum : Nat) (counts : Nat → Nat) : Prop :=
  ∀ bits, 1 ≤ bits → bits ≤ maximum →
    lengthCount after tree maxCode (Int.ofNat bits) = counts bits

/-- Exact operational outcome of the two length-assignment paths.  With no
overflow the original semantic depths are retained.  Otherwise the concrete
rebalance schedule is retained together with the descending suffix assignment
performed by `repairOverflow`. -/
def LengthAssignmentOutcome (before after : Globals)
    (statePtr tree maxCode maxLength : Int) : Prop :=
  ∃ depthOf : Int → Nat,
    DepthAssignment before statePtr tree depthOf ∧
    let counts := initialHistogram before tree maxCode depthOf maxLength.toNat
    let overflow := initialOverflow before statePtr depthOf maxLength.toNat
    (overflow = 0 ∧
        ∀ node, node ∈ activeLeaves before tree maxCode →
          nodeLength after tree node = depthOf node) ∨
      (∃ repaired,
        0 < overflow ∧
        RebalanceSchedule maxLength.toNat counts overflow repaired ∧
        DescendingHistogramReady repaired maxLength.toNat
          (activeLeaves before tree maxCode).length ∧
        LengthsMatchCounts after tree maxCode maxLength.toNat repaired ∧
        SuffixLeafLengthsMonotone before after statePtr tree maxCode)

def Success (before after : Globals) (statePtr tree maxCode maxLength
    kind hasStatic : Int) : Prop :=
  UnchangedOutside before after (MayWrite before statePtr tree hasStatic) ∧
    ArenaReady after ∧
    StaticImagePreserved before after ∧
    AllLengthsBounded after tree maxCode maxLength ∧
    ActiveLengthsBounded before after tree maxCode maxLength ∧
    LengthHistogram after statePtr tree maxCode maxLength ∧
    KraftCompatible after tree maxCode (statePtr + DeflateState.blCount) ∧
    PreservesNormalizedLengths before after tree (nodeCapacity kind) ∧
    SuffixNormalized before after statePtr tree ∧
    TreeForKind statePtr tree kind ∧
    LengthAssignmentOutcome before after statePtr tree maxCode maxLength ∧
    (RawFrequenciesNormalized before tree maxCode →
      CostAccounting before after statePtr tree maxCode kind hasStatic)

def Post (before after : Globals) (statePtr tree maxCode maxLength
    kind hasStatic : Int) : Prop :=
  Success before after statePtr tree maxCode maxLength kind hasStatic
end LHL.Bench.Clib.Zlib.IntermediateSpecs.GenBitlen
end
