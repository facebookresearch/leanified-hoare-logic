-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiWindup
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.BuildBlTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.BuildTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.CompressDynamicBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.CompressDynamicBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.CompressFixedBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.InitBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthExtra
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.ScanTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.SendAllTrees
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.SendBits
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.TrStoredBlock

/-!
# `tr_flush_block`: definitions

The definitions filed under `TrFlushBlock` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/TrFlushBlock.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def symbolBitCount (state : Globals)
    (statePtr literalTree distanceTree index : Int) : Int :=
  let distance := CompressDynamicBlock.symbolDistance state statePtr index
  let literal := CompressDynamicBlock.symbolLiteral state statePtr index
  if distance = 0 then
    GenBitlen.treeLength state literalTree literal
  else
    let lengthCode := LengthCode.value literal
    let adjusted := BV.binaryTotal 32 .sub distance 1
    let distanceCode := DistanceCode.value adjusted
    GenBitlen.treeLength state literalTree (lengthCode + 257) +
      LengthExtra.value lengthCode +
      GenBitlen.treeLength state distanceTree distanceCode +
      DistanceExtra.value distanceCode
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Bit cost of one run emitted by `sendRunEffect`.  Tree reads are stable
through `send_bits`, so this arithmetic view does not need to thread the
intermediate output states. -/
def sendRunBits
    (state : Globals) (statePtr previous current count minCount : Int) : Int :=
  let blTree := statePtr + DeflateState.blTree
  if count < minCount then
    count * GenBitlen.treeLength state blTree current
  else if current ≠ 0 then
    (if current ≠ previous then
      GenBitlen.treeLength state blTree current
    else 0) + GenBitlen.treeLength state blTree 16 + 2
  else if count <= 10 then
    GenBitlen.treeLength state blTree 17 + 3
  else
    GenBitlen.treeLength state blTree 18 + 7

def loopBits (statePtr tree : Int) :
    Nat -> Nat -> Int -> Int -> Int -> Int -> Int -> Globals -> Int
  | 0, _, _, _, _, _, _, _ => 0
  | remaining + 1, n, previous, next, count, maxCount, minCount, state =>
      let current := next
      let following := GenBitlen.treeLength state tree (Int.ofNat n + 1)
      let nextCount := count + 1
      if nextCount < maxCount ∧ current = following then
        loopBits statePtr tree remaining (n + 1) previous following
          nextCount maxCount minCount state
      else
        let bounds := ScanTree.repeatBounds current following
        sendRunBits state statePtr previous current nextCount minCount +
          loopBits statePtr tree remaining (n + 1) current following 0
            bounds.1 bounds.2 state

/-- Total number of bits emitted by `effect`. -/
def SendTree.bitCount (state : Globals) (statePtr tree maxCode : Int) : Int :=
  let next := GenBitlen.treeLength state tree 0
  let bounds := if next = 0 then (138, 3) else (7, 4)
  loopBits statePtr tree (maxCode.toNat + 1) 0 (-1) next 0
    bounds.1 bounds.2 state
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock.SendAllTrees
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Exact number of bits emitted by `send_all_trees`: fourteen count bits,
three bits per transmitted bit-length rank, then the two run-coded trees. -/
def bitCount
    (state : Globals) (statePtr lcodes dcodes blcodes : Int) : Int :=
  14 + 3 * blcodes +
    SendTree.bitCount state statePtr
      (statePtr + DeflateState.dynLtree) (lcodes - 1) +
    SendTree.bitCount state statePtr
      (statePtr + DeflateState.dynDtree) (dcodes - 1)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock.SendAllTrees
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def literalTreeArgs (statePtr : Int) : List Int :=
  [statePtr, statePtr + DeflateState.dynLtree,
    statePtr + DeflateState.lDesc, 286, 257, 15, 1, 1]

def distanceTreeArgs (statePtr : Int) : List Int :=
  [statePtr, statePtr + DeflateState.dynDtree,
    statePtr + DeflateState.dDesc, 30, 0, 15, 2, 1]

def compressedLengthBytes (state : Globals) (statePtr field : Int) : Int :=
  BV.binaryTotal 64 .lshr
    (BV.binaryTotal 64 .add (PutByte.cell state (statePtr + field)) 10) 3

def selectedOptLength (state : Globals) (statePtr : Int) : Int :=
  let dynamicLength := compressedLengthBytes state statePtr DeflateState.optLen
  let staticLength := compressedLengthBytes state statePtr DeflateState.staticLen
  if BV.relation 64 .ule staticLength dynamicLength ||
      PutByte.cell state (statePtr + DeflateState.strategy) = Constants.Z_FIXED then
    staticLength
  else dynamicLength

/-- Reads performed by `buildCandidateTrees` itself after its three calls. -/
def SelectionReadsValid (state : Globals) (statePtr : Int) : Prop :=
  PutByte.ValidRead state (statePtr + DeflateState.optLen) 1 ∧
    PutByte.ValidRead state (statePtr + DeflateState.staticLen) 1 ∧
    (BV.relation 64 .ule
          (compressedLengthBytes state statePtr DeflateState.staticLen)
          (compressedLengthBytes state statePtr DeflateState.optLen) = true ∨
      PutByte.ValidRead state (statePtr + DeflateState.strategy) 1)

/-- The `init_block` call and optional `bi_windup` at the common tail. -/
def FinalizationReady (state : Globals) (statePtr last : Int) : Prop :=
  InitBlock.exactSpec.pre [statePtr] state ∧
    ∀ reset,
      InitBlock.exactSpec.post [statePtr] state reset →
        last ≠ 0 → BiWindup.exactSpec.pre [statePtr] reset

/-- Exact number of dynamic-body bits emitted before record `count`. -/
def dynamicPrefixBits (state : Globals) (statePtr : Int) (count : Nat) : Int :=
  ((List.range count).map fun ordinal =>
    TrFlushBlock.symbolBitCount state statePtr
      (statePtr + DeflateState.dynLtree)
      (statePtr + DeflateState.dynDtree)
      (3 * Int.ofNat ordinal)).sum

/-- Prefix-wise alias safety for the pending/symbol-buffer overlay.  Before a
record is read, bytes emitted by the dynamic header and preceding records must
remain before that record.  A total-size budget alone is not sufficient. -/
def DynamicPrefixSafety (state : Globals) (statePtr maxBlIndex : Int) : Prop :=
  let lcodes := PutByte.cell state (statePtr + DeflateState.lDesc + 1) + 1
  let dcodes := PutByte.cell state (statePtr + DeflateState.dDesc + 1) + 1
  let treeBits := SendAllTrees.bitCount state statePtr lcodes dcodes
    (maxBlIndex + 1)
  let total := (PutByte.cell state (statePtr + DeflateState.symNext)).toNat / 3
  ∀ count : Nat, count < total →
    PutByte.cell state (statePtr + DeflateState.pending) +
        (BV.norm 32 (PutByte.cell state (BiWindup.biValidAddr statePtr)) + 3 + treeBits +
          dynamicPrefixBits state statePtr count + 7) / 8 ≤
      PutByte.cell state (statePtr + DeflateState.litBufsize) + 3 * Int.ofNat count

/-- Every relational callee
output must make the rest of the caller safe. -/
inductive SelectedBlockReady (state : Globals)
    (statePtr buf storedLen last maxBlIndex : Int) : Prop where
  | stored
      (chosen : BV.relation 64 .ule
        (BV.binaryTotal 64 .add storedLen 4)
        (selectedOptLength state statePtr) = true)
      (buffer : buf ≠ 0)
      (ready : TrStoredBlock.exactSpec.pre [statePtr, buf, storedLen, last] state)
      (next : ∀ emitted,
        TrStoredBlock.exactSpec.post [statePtr, buf, storedLen, last] state emitted →
          FinalizationReady emitted statePtr last) :
      SelectedBlockReady state statePtr buf storedLen last maxBlIndex
  | fixed
      (storedRejected : BV.relation 64 .ule
          (BV.binaryTotal 64 .add storedLen 4)
          (selectedOptLength state statePtr) = false ∨ buf = 0)
      (chosen : BV.relation 64 .eq
        (compressedLengthBytes state statePtr DeflateState.staticLen)
        (selectedOptLength state statePtr) = true)
      (headerReady : SendBits.exactSpec.pre
        [statePtr, BV.binaryTotal 32 .add 2 last, 3] state)
      (next : ∀ header,
        SendBits.exactSpec.post [statePtr, BV.binaryTotal 32 .add 2 last, 3]
            state header →
          CompressFixedBlock.exactSpec.pre [statePtr] header ∧
            ∀ emitted, CompressFixedBlock.exactSpec.post [statePtr] header emitted →
              FinalizationReady emitted statePtr last) :
      SelectedBlockReady state statePtr buf storedLen last maxBlIndex
  | dynamic
      (storedRejected : BV.relation 64 .ule
          (BV.binaryTotal 64 .add storedLen 4)
          (selectedOptLength state statePtr) = false ∨ buf = 0)
      (fixedRejected : BV.relation 64 .eq
        (compressedLengthBytes state statePtr DeflateState.staticLen)
        (selectedOptLength state statePtr) = false)
      (prefixSafety : DynamicPrefixSafety state statePtr maxBlIndex)
      (headerReady : SendBits.exactSpec.pre
        [statePtr, BV.binaryTotal 32 .add 4 last, 3] state)
      (next : ∀ header,
        SendBits.exactSpec.post [statePtr, BV.binaryTotal 32 .add 4 last, 3]
            state header →
          PutByte.ValidRead header (statePtr + DeflateState.lDesc + 1) 1 ∧
            PutByte.ValidRead header (statePtr + DeflateState.dDesc + 1) 1 ∧
            let lcodes := PutByte.cell header (statePtr + DeflateState.lDesc + 1) + 1
            let dcodes := PutByte.cell header (statePtr + DeflateState.dDesc + 1) + 1
            SendAllTrees.exactSpec.pre
                [statePtr, lcodes, dcodes, maxBlIndex + 1] header ∧
              ∀ trees,
                SendAllTrees.exactSpec.post
                    [statePtr, lcodes, dcodes, maxBlIndex + 1] header trees →
                  CompressDynamicBlock.exactSpec.pre
                    [statePtr, statePtr + DeflateState.dynLtree,
                      statePtr + DeflateState.dynDtree] trees ∧
                    ∀ emitted,
                      CompressDynamicBlock.exactSpec.post
                          [statePtr, statePtr + DeflateState.dynLtree,
                            statePtr + DeflateState.dynDtree]
                          trees emitted →
                        FinalizationReady emitted statePtr last) :
      SelectedBlockReady state statePtr buf storedLen last maxBlIndex

def CompressedReady
    (state : Globals) (statePtr buf storedLen last : Int) : Prop :=
  BuildTree.spec.pre (literalTreeArgs statePtr) state ∧
    ∀ afterLiteral,
      BuildTree.spec.post (literalTreeArgs statePtr) state afterLiteral →
        BuildTree.spec.pre (distanceTreeArgs statePtr) afterLiteral ∧
          ∀ afterDistance,
            BuildTree.spec.post (distanceTreeArgs statePtr)
                afterLiteral afterDistance →
              BuildBlTree.spec.pre [statePtr] afterDistance ∧
                ∀ maxBlIndex afterBitLengths,
                  BuildBlTree.spec.post [statePtr] afterDistance maxBlIndex
                      afterBitLengths →
                    SelectionReadsValid afterBitLengths statePtr ∧
                      SelectedBlockReady afterBitLengths statePtr buf storedLen
                        last maxBlIndex

def LevelZeroReady
    (state : Globals) (statePtr buf storedLen last : Int) : Prop :=
  TrStoredBlock.exactSpec.pre [statePtr, buf, storedLen, last] state ∧
    ∀ emitted,
      TrStoredBlock.exactSpec.post [statePtr, buf, storedLen, last] state emitted →
        FinalizationReady emitted statePtr last

def Ready (state : Globals) (statePtr buf storedLen last : Int) : Prop :=
  PutByte.ValidRead state (statePtr + DeflateState.level) 1 ∧
    if 0 < PutByte.cell state (statePtr + DeflateState.level) then
      CompressedReady state statePtr buf storedLen last
    else LevelZeroReady state statePtr buf storedLen last

/-- A relational description of the common tail after a block was emitted. -/
inductive Finalization (state : Globals) (statePtr last : Int) : Globals → Prop where
  | notLast
      (condition : last = 0)
      (reset : Globals)
      (resetPost : InitBlock.exactSpec.post [statePtr] state reset) :
      Finalization state statePtr last reset
  | last
      (condition : last ≠ 0)
      (reset : Globals)
      (resetPost : InitBlock.exactSpec.post [statePtr] state reset)
      (final : Globals)
      (windupPost : BiWindup.exactSpec.post [statePtr] reset final) :
      Finalization state statePtr last final

/-- The call trace of the selected stored, fixed, or dynamic emitter. -/
inductive SelectedBlockEmission (state : Globals)
    (statePtr buf storedLen last maxBlIndex : Int) : Globals → Prop where
  | stored
      (chosen : BV.relation 64 .ule
        (BV.binaryTotal 64 .add storedLen 4)
        (selectedOptLength state statePtr) = true)
      (buffer : buf ≠ 0)
      (emitted : Globals)
      (emission : TrStoredBlock.exactSpec.post
        [statePtr, buf, storedLen, last] state emitted) :
      SelectedBlockEmission state statePtr buf storedLen last maxBlIndex emitted
  | fixed
      (storedRejected : BV.relation 64 .ule
          (BV.binaryTotal 64 .add storedLen 4)
          (selectedOptLength state statePtr) = false ∨ buf = 0)
      (chosen : BV.relation 64 .eq
        (compressedLengthBytes state statePtr DeflateState.staticLen)
        (selectedOptLength state statePtr) = true)
      (header : Globals)
      (headerPost : SendBits.exactSpec.post
        [statePtr, BV.binaryTotal 32 .add 2 last, 3] state header)
      (emitted : Globals)
      (emission : CompressFixedBlock.exactSpec.post [statePtr] header emitted) :
      SelectedBlockEmission state statePtr buf storedLen last maxBlIndex emitted
  | dynamic
      (storedRejected : BV.relation 64 .ule
          (BV.binaryTotal 64 .add storedLen 4)
          (selectedOptLength state statePtr) = false ∨ buf = 0)
      (fixedRejected : BV.relation 64 .eq
        (compressedLengthBytes state statePtr DeflateState.staticLen)
        (selectedOptLength state statePtr) = false)
      (header : Globals)
      (headerPost : SendBits.exactSpec.post
        [statePtr, BV.binaryTotal 32 .add 4 last, 3] state header)
      (trees : Globals)
      (treesPost : SendAllTrees.exactSpec.post
        [statePtr,
          PutByte.cell header (statePtr + DeflateState.lDesc + 1) + 1,
          PutByte.cell header (statePtr + DeflateState.dDesc + 1) + 1,
          maxBlIndex + 1]
        header trees)
      (emitted : Globals)
      (emission : CompressDynamicBlock.exactSpec.post
        [statePtr, statePtr + DeflateState.dynLtree,
          statePtr + DeflateState.dynDtree]
        trees emitted) :
      SelectedBlockEmission state statePtr buf storedLen last maxBlIndex emitted

structure CompressedPlan (state : Globals)
    (statePtr buf storedLen last : Int) (final : Globals) where
  afterLiteral : Globals
  literalTree : BuildTree.spec.post (literalTreeArgs statePtr)
    state afterLiteral
  afterDistance : Globals
  distanceTree : BuildTree.spec.post (distanceTreeArgs statePtr)
    afterLiteral afterDistance
  maxBlIndex : Int
  afterBitLengths : Globals
  bitLengthTree : BuildBlTree.spec.post [statePtr] afterDistance maxBlIndex
    afterBitLengths
  emitted : Globals
  emission : SelectedBlockEmission afterBitLengths statePtr buf storedLen last
    maxBlIndex emitted
  finalized : Finalization emitted statePtr last final

inductive Plan (state : Globals)
    (statePtr buf storedLen last : Int) : Globals → Prop where
  | levelZero
      (level : PutByte.cell state (statePtr + DeflateState.level) ≤ 0)
      (emitted : Globals)
      (emission : TrStoredBlock.exactSpec.post
        [statePtr, buf, storedLen, last] state emitted)
      (finalized : Finalization emitted statePtr last final) :
      Plan state statePtr buf storedLen last final
  | compressed
      (level : 0 < PutByte.cell state (statePtr + DeflateState.level))
      (plan : CompressedPlan state statePtr buf storedLen last final) :
      Plan state statePtr buf storedLen last final
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
end
