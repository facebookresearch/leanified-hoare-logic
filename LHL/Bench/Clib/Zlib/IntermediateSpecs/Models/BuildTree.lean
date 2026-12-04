-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenCodes
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `build_tree`: definitions

The definitions filed under `BuildTree` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/BuildTree.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The length vector whose canonical codes are materialized by `gen_codes`.
Keeping this definition in the public contract makes the value-level code
assignment available to the fixed and dynamic emitter refinements. -/
def lengthVector (state : Globals) (tree maxCode : Int) : List Nat :=
  (List.range (maxCode.toNat + 1)).map fun node =>
    GenBitlen.nodeLength state tree (Int.ofNat node)

/-- Every active tree entry contains exactly the low-first RFC canonical code
for the length vector observed before `gen_codes` runs. -/
def CanonicalCodes (before after : Globals) (tree maxCode : Int) : Prop :=
  let lengths := lengthVector before tree maxCode
  ∀ node, node ≤ maxCode.toNat →
    let width := lengths.getD node 0
    width ≠ 0 →
      GenCodes.nodeCode after tree (Int.ofNat node) =
        Int.ofNat (ZlibFormat.reverseBits
          (ZlibFormat.canonicalCode lengths node) width)

/-- The raw code cell of every active node up to `max_code` holds a 16-bit
value: `gen_codes` stores the reversed code through a 16-bit C field.  Callers
that send the raw cell (`send_code`) need this beyond the 16-bit view
`nodeCode`. -/
def RawCodesNormalized (state : Globals) (tree maxCode : Int) : Prop :=
  ∀ node : Nat, node ≤ maxCode.toNat →
    GenBitlen.nodeLength state tree (Int.ofNat node) ≠ 0 →
      0 ≤ GenCodes.treeCode state tree (Int.ofNat node) ∧
        GenCodes.treeCode state tree (Int.ofNat node) < 65536
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Total weight of the first `n` symbols. -/
def total (n : Nat) (f : Nat → Nat) : Nat :=
  ((List.range n).map f).sum

/-- Binary merge trees over symbol leaves. -/
inductive HTree where
  | leaf (sym : Nat)
  | node (left right : HTree)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree.HTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def weight (w : Nat → Nat) : HTree → Nat
  | leaf s => w s
  | node a b => weight w a + weight w b

/-- `(symbol, depth)` for every leaf. -/
def leafDepths : HTree → List (Nat × Nat)
  | leaf s => [(s, 0)]
  | node a b => (leafDepths a ++ leafDepths b).map fun p => (p.1, p.2 + 1)

/-- Depths of all non-root nodes (leaves and internal nodes). -/
def nodeDepths : HTree → List Nat
  | leaf _ => []
  | node a b => ((0 :: nodeDepths a) ++ (0 :: nodeDepths b)).map (· + 1)

def depthOf (t : HTree) (x : Nat) : Nat :=
  ((t.leafDepths.find? fun p => p.1 == x).map (·.2)).getD 0

/-- `gen_bitlen`'s `overflow`: non-root nodes whose depth exceeds `maxLen`
(counted with the clamped parent length, which is the same set). -/
def overflow (t : HTree) (maxLen : Nat) : Nat :=
  (t.nodeDepths.filter fun d => maxLen < d).length
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree.HTree
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Huffman merging with arbitrary tie-breaking: repeatedly merge two trees
whose weights are minimal in the forest.  zlib's `(freq, depth)` heap order is
one such choice. -/
inductive HuffRun (w : Nat → Nat) : List HTree → HTree → Prop where
  | done (t : HTree) : HuffRun w [t] t
  | step {forest rest : List HTree} {a b result : HTree} :
      forest.Perm (a :: b :: rest) →
      (∀ c ∈ rest, a.weight w ≤ c.weight w ∧ b.weight w ≤ c.weight w) →
      HuffRun w (HTree.node a b :: rest) result →
      HuffRun w forest result

/-- `build_tree`'s padding: the leaves are the active symbols, plus forced
unit-weight leaves while there are fewer than two. -/
structure Padding (n : Nat) (f : Nat → Nat) (leaves : List Nat)
    (w : Nat → Nat) : Prop where
  nodup : leaves.Nodup
  bound : ∀ x ∈ leaves, x < n
  active : ∀ x, x < n → 0 < f x → x ∈ leaves
  activeWeight : ∀ x ∈ leaves, 0 < f x → w x = f x
  forced : ∀ x ∈ leaves, f x = 0 → w x = 1
  two : 2 ≤ leaves.length
  fewForced : ∀ x ∈ leaves, f x = 0 →
    ((List.range n).filter fun y => 0 < f y).length < 2
  /-- zlib pads only `while (heap_len < 2)`: with a forced leaf there are
  exactly two leaves (without this, the model admits arbitrarily many unit
  leaves and `HonestOfModel` is false). -/
  forcedTwo : ∀ x ∈ leaves, f x = 0 → leaves.length = 2

/-- Clamped length histogram (`bl_count` after the `gen_bitlen` scan). -/
def clampedCounts (maxLen : Nat) (depths : List Nat) (b : Nat) : Nat :=
  (depths.filter fun d => min d maxLen == b).length

/-- Deepest nonempty level `≤ start`, `0` if none (`while (bl_count[bits] == 0)
bits--`). -/
def deepestNonempty (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => if c (b + 1) ≠ 0 then b + 1 else deepestNonempty c b

/-- One step of zlib's overflow repair:
`bl_count[bits]--; bl_count[bits+1] += 2; bl_count[max_length]--`. -/
def repairStep (maxLen : Nat) (c : Nat → Nat) : Nat → Nat :=
  let bits := deepestNonempty c (maxLen - 1)
  let c1 : Nat → Nat := fun x => if x = bits then c x - 1 else c x
  let c2 : Nat → Nat := fun x => if x = bits + 1 then c1 x + 2 else c1 x
  fun x => if x = maxLen then c2 x - 1 else c2 x

/-- The repaired histogram: `do { step; overflow -= 2 } while (overflow > 0)`,
i.e. `⌈overflow / 2⌉` steps. -/
def repairedCounts (maxLen overflow : Nat) (c : Nat → Nat) : Nat → Nat :=
  Nat.repeat (repairStep maxLen) ((overflow + 1) / 2) c

def lengthSeq (maxLen : Nat) (c : Nat → Nat) : List Nat :=
  (List.range maxLen).flatMap fun j =>
    List.replicate (c (maxLen - j)) (maxLen - j)

/-- **Relational model of `build_tree`'s code lengths** for `n` symbols with
frequencies `f` and length limit `maxLen`. -/
def HuffLengthsModel (n : Nat) (f : Nat → Nat) (maxLen : Nat)
    (l : Nat → Nat) : Prop :=
  ∃ (leaves : List Nat) (w : Nat → Nat) (t : HTree) (order : List Nat),
    Padding n f leaves w ∧
    HuffRun w (leaves.map HTree.leaf) t ∧
    order.Perm leaves ∧
    order.Pairwise (fun a b => w a ≤ w b) ∧
    (∀ x, x < n → x ∉ leaves → l x = 0) ∧
    (t.overflow maxLen = 0 → ∀ x ∈ leaves, l x = t.depthOf x) ∧
    (t.overflow maxLen ≠ 0 →
      order.map l =
        lengthSeq maxLen
          (repairedCounts maxLen (t.overflow maxLen)
            (clampedCounts maxLen (leaves.map t.depthOf))))

/-- Frequency of symbol `x` in tree `tree` (the 16-bit `Freq` field). -/
def freqOf (state : Globals) (tree : Int) (x : Nat) : Nat :=
  (BV.norm 16 (PutByte.cell state (GenBitlen.treeAddress tree (Int.ofNat x) 0))).toNat

/-- Code length of symbol `x` in tree `tree` (the 16-bit `Len` field). -/
def lenOf (state : Globals) (tree : Int) (x : Nat) : Nat :=
  (GenBitlen.treeLength state tree (Int.ofNat x)).toNat
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def Profile (statePtr tree desc elems extraBase maxLength kind hasStatic : Int) :
    Prop :=
  (tree = statePtr + DeflateState.dynLtree ∧
      desc = statePtr + DeflateState.lDesc ∧ elems = 286 ∧
      extraBase = 257 ∧ maxLength = 15 ∧ kind = 1 ∧ hasStatic = 1) ∨
    (tree = statePtr + DeflateState.dynDtree ∧
      desc = statePtr + DeflateState.dDesc ∧ elems = 30 ∧
      extraBase = 0 ∧ maxLength = 15 ∧ kind = 2 ∧ hasStatic = 1) ∨
    (tree = statePtr + DeflateState.blTree ∧
      desc = statePtr + DeflateState.blDesc ∧ elems = 19 ∧
      extraBase = 0 ∧ maxLength = 7 ∧ kind = 0 ∧ hasStatic = 0)

def paddedLeafCount (state : Globals) (tree elems : Int) : Nat :=
  max 2 (GenBitlen.activeLeaves state tree (elems - 1)).length

def WorkspaceSeparated
    (state : Globals) (statePtr tree desc elems : Int) : Prop :=
  PairwiseDisjoint
    [(tree, (2 * elems + 1) * DeflateState.ctDataCells),
     (desc + 1, 1),
     (statePtr + DeflateState.heap, DeflateState.heapCells),
     (statePtr + DeflateState.heapLen, 1),
     (statePtr + DeflateState.heapMax, 1),
     (statePtr + DeflateState.depth, DeflateState.depthCells),
     (statePtr + DeflateState.blCount, DeflateState.blCountCells),
     (statePtr + DeflateState.optLen, 1),
     (statePtr + DeflateState.staticLen, 1),
     (state.vars "heap_top", 16)]

def Ready (state : Globals) (statePtr tree desc elems extraBase maxLength
    kind hasStatic : Int) : Prop :=
  Profile statePtr tree desc elems extraBase maxLength kind hasStatic ∧
    3 ≤ elems ∧ elems ≤ 286 ∧
    (kind = 1 → GenBitlen.activeNode state tree 256) ∧
    paddedLeafCount state tree elems ≤ 2 ^ maxLength.toNat ∧
    GenBitlen.UserRegion state statePtr DeflateState.size ∧
    RegionValid state tree
      ((2 * elems + 1) * DeflateState.ctDataCells) ∧
    RegionValid state (desc + 1) 1 ∧
    RegionValid state (statePtr + DeflateState.heap) DeflateState.heapCells ∧
    RegionValid state (statePtr + DeflateState.heapLen) 1 ∧
    RegionValid state (statePtr + DeflateState.heapMax) 1 ∧
    RegionValid state (statePtr + DeflateState.depth) DeflateState.depthCells ∧
    RegionValid state (statePtr + DeflateState.blCount)
      DeflateState.blCountCells ∧
    RegionValid state (statePtr + DeflateState.optLen) 1 ∧
    RegionValid state (statePtr + DeflateState.staticLen) 1 ∧
    GenBitlen.ArenaReady state ∧ state.vars "heap_top" + 16 ≤ state.vars "mem_cap" ∧
    RegionValid state (state.vars "heap_top") 16 ∧
    WorkspaceSeparated state statePtr tree desc elems

def MayWrite (before : Globals) (statePtr tree desc elems hasStatic address : Int) :
    Prop :=
  GenBitlen.InRegion address tree
      ((2 * elems + 1) * DeflateState.ctDataCells) ∨
    address = desc + 1 ∨
    GenBitlen.InRegion address (statePtr + DeflateState.heap)
      DeflateState.heapCells ∨
    address = statePtr + DeflateState.heapLen ∨
    address = statePtr + DeflateState.heapMax ∨
    GenBitlen.InRegion address (statePtr + DeflateState.depth)
      DeflateState.depthCells ∨
    GenBitlen.InRegion address (statePtr + DeflateState.blCount)
      DeflateState.blCountCells ∨
    address = statePtr + DeflateState.optLen ∨
    (hasStatic ≠ 0 ∧ address = statePtr + DeflateState.staticLen) ∨
    GenBitlen.InRegion address (before.vars "heap_top") 16

/-- `build_tree` stores every leaf length through a 16-bit C field.  Stating
this explicitly lets callers that inspect the raw field (rather than its
bit-vector interpretation) reuse the canonical contract. -/
def RawLengthsNormalized (state : Globals) (tree elems : Int) : Prop :=
  ∀ node, 0 ≤ node → node < elems →
    GenBitlen.treeRawLength state tree node =
      GenBitlen.treeLength state tree node

/-- Every leaf whose input frequency is nonzero is covered by the published
`max_code`.  Combined with
`ActiveLengthsBounded`, it guarantees a nonzero code length for every symbol
recorded before the tree was built. -/
def ActiveLeavesCovered (before after : Globals)
    (tree desc elems : Int) : Prop :=
  ∀ node, 0 ≤ node → node < elems → GenBitlen.activeNode before tree node →
    node ≤ PutByte.cell after (desc + 1)

def SuffixLengthsZero (after : Globals) (tree desc elems : Int) : Prop :=
  ∀ node, PutByte.cell after (desc + 1) < node → node < elems →
    GenBitlen.treeLength after tree node = 0

/-- Exact modulo-64 cost of the original leaf frequencies.  `build_tree` may
temporarily inject up to two unit-frequency leaves so that a Huffman tree can
be built; its prologue compensates `opt_len`/`static_len` for those artificial
leaves.  Consequently the public cost is expressed against `before`, not the
state passed to `gen_bitlen`. -/
def CostAccounting (before after : Globals)
    (statePtr tree desc kind hasStatic : Int) : Prop :=
  let maxCode := PutByte.cell after (desc + 1)
  PutByte.cell after (statePtr + DeflateState.optLen) =
      BV.norm 64 (PutByte.cell before (statePtr + DeflateState.optLen) +
        GenBitlen.TreeOptBits before after tree maxCode kind) ∧
    (hasStatic = 0 →
      PutByte.cell after (statePtr + DeflateState.staticLen) =
        PutByte.cell before (statePtr + DeflateState.staticLen)) ∧
    (hasStatic ≠ 0 →
      PutByte.cell after (statePtr + DeflateState.staticLen) =
        BV.norm 64 (PutByte.cell before (statePtr + DeflateState.staticLen) +
          GenBitlen.TreeStaticBits before tree maxCode kind))

/-- The concrete `gen_bitlen` execution retained by `build_tree`.

-/
def GenBitlenHistory (after : Globals)
    (statePtr tree desc maxLength kind hasStatic : Int) : Prop :=
  let maxCode := PutByte.cell after (desc + 1)
  ∃ weightSource bitBefore bitAfter,
    GenBitlen.Post bitBefore bitAfter statePtr tree maxCode maxLength kind
      hasStatic ∧
    (∀ node, 0 ≤ node → node ≤ maxCode →
      GenBitlen.nodeLength after tree node =
        GenBitlen.nodeLength bitAfter tree node) ∧
    (((GenBitlen.activeLeaves weightSource tree maxCode).map fun node =>
        BV.norm 16 (PutByte.cell weightSource (GenBitlen.treeAddress tree node 0))).sum <
          65536 →
      let heapMax := PutByte.cell bitBefore (statePtr + DeflateState.heapMax)
      ((GenBitlen.heapSuffix bitBefore statePtr heapMax).filter fun node =>
        decide (node ≤ maxCode)).Pairwise fun earlier later =>
          BV.norm 16 (PutByte.cell weightSource
              (GenBitlen.treeAddress tree later 0)) ≤
            BV.norm 16 (PutByte.cell weightSource
              (GenBitlen.treeAddress tree earlier 0)))

/-- **Huffman code lengths** (w14): the lengths written by `build_tree` are
those of a Huffman merge of the input frequencies (any tie-breaking), with
zlib's overflow repair applied in weight order (`HuffLengthsModel`).  The
hypothesis bounds the padded active mass by `2^16`, so that the 16-bit merged
frequencies never wrap. -/
def HuffmanLengths (before after : Globals) (tree elems maxLength : Int) : Prop :=
  IntermediateSpecs.BuildTree.total elems.toNat
      (IntermediateSpecs.BuildTree.freqOf before tree) + 2 < 65536 →
    IntermediateSpecs.BuildTree.HuffLengthsModel elems.toNat
      (IntermediateSpecs.BuildTree.freqOf before tree) maxLength.toNat
      (IntermediateSpecs.BuildTree.lenOf after tree)

def BuiltTree
    (before after : Globals) (statePtr tree desc elems maxLength kind
      hasStatic : Int) : Prop :=
  GenBitlen.UnchangedOutside before after
      (MayWrite before statePtr tree desc elems hasStatic) ∧
    GenBitlen.ArenaReady after ∧
    GenBitlen.StaticImagePreserved before after ∧
    GenBitlen.TreeForKind statePtr tree kind ∧
    RawLengthsNormalized after tree elems ∧
    let maxCode := PutByte.cell after (desc + 1)
    1 ≤ maxCode ∧ maxCode < elems ∧
      GenBitlen.AllLengthsBounded after tree maxCode maxLength ∧
      GenBitlen.ActiveLengthsBounded before after tree maxCode maxLength ∧
      GenBitlen.LengthHistogram after statePtr tree maxCode maxLength ∧
      GenBitlen.KraftCompatible after tree maxCode
        (statePtr + DeflateState.blCount) ∧
      GenCodes.CodesFitLengths after tree maxCode ∧
      GenCodes.PrefixFreeCodes after tree maxCode ∧
      BuildTree.CanonicalCodes after after tree maxCode ∧
      ActiveLeavesCovered before after tree desc elems ∧
      (GenBitlen.RawFrequenciesNormalized before tree (elems - 1) →
        CostAccounting before after statePtr tree desc kind hasStatic) ∧
      SuffixLengthsZero after tree desc elems ∧
      GenBitlenHistory after statePtr tree desc maxLength kind hasStatic ∧
      HuffmanLengths before after tree elems maxLength ∧
      BuildTree.RawCodesNormalized after tree maxCode
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
end
