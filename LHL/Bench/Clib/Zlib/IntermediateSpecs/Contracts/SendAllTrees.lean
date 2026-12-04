-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendAllTrees
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.SendTree

/-!
# `send_all_trees`: contract

The contract of `SendAllTrees`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendAllTrees
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, lcodes, dcodes, blcodes] =>
        Ready state statePtr lcodes dcodes blcodes
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, lcodes, dcodes, blcodes] =>
        final = effect state statePtr lcodes dcodes blcodes
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendAllTrees
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendAllTrees
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `send_all_trees(s, lcodes, dcodes, blcodes)` appends a dynamic block's
header after its type bits (`dynamicHeader`): the code counts, the
bit-length code's lengths in RFC 1951's order, then the literal/length and
distance code lengths run-length encoded in the bit-length code. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, lcodes, dcodes, blcodes] =>
        RegionValid state statePtr DeflateState.size ∧
          257 ≤ lcodes ∧ lcodes ≤ 286 ∧ 1 ≤ dcodes ∧ dcodes ≤ 30 ∧
          4 ≤ blcodes ∧ blcodes ≤ 19 ∧
          Functional.Huffman.CodeLengths state statePtr (Functional.Huffman.literalTree statePtr)
            (lcodes - 1) ∧
          Functional.Huffman.CodeLengths state statePtr (Functional.Huffman.distanceTree statePtr)
            (dcodes - 1) ∧
          Functional.Huffman.lengthOf state (Functional.Huffman.literalTree statePtr)
            lcodes.toNat = 65535 ∧
          Functional.Huffman.lengthOf state (Functional.Huffman.distanceTree statePtr)
            dcodes.toNat = 65535 ∧
          Functional.Huffman.TreeCodes state (Functional.Huffman.bitLengthTree statePtr) 19 ∧
          (∀ symbol, symbol < 19 →
            Functional.Huffman.lengthOf state (Functional.Huffman.bitLengthTree statePtr) symbol ≤ 7) ∧
          Functional.Stream.StaticImage state ∧
          Functional.Output.Room state statePtr (2 * (lcodes + dcodes).toNat + 16) ∧
          Functional.Output.Canonical state statePtr ∧
          SendTree.BitLengthCells16 state statePtr ∧
          SendTree.RunsCoded state statePtr (Functional.Huffman.literalTree statePtr) (lcodes - 1) ∧
          SendTree.RunsCoded state statePtr (Functional.Huffman.distanceTree statePtr) (dcodes - 1) ∧
          StaticMemory.firstFree ≤ statePtr ∧
          StaticMemory.firstFree ≤ Functional.Output.pendingBuf state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, lcodes, dcodes, blcodes] =>
        Functional.Output.Appends state final statePtr
          (Functional.Huffman.dynamicHeader
            (Functional.Huffman.lengths state (Functional.Huffman.bitLengthTree statePtr) 19)
            (Functional.Huffman.lengths state (Functional.Huffman.literalTree statePtr)
              lcodes.toNat)
            (Functional.Huffman.lengths state (Functional.Huffman.distanceTree statePtr)
              dcodes.toNat)
            blcodes.toNat)
          (2 * (lcodes + dcodes).toNat + 16)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendAllTrees
end
