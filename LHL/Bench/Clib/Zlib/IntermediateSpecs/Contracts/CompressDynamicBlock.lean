-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.CompressDynamicBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Huffman
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.CompressFixedBlock

/-!
# `compress_dynamic_block`: contract

The contract of `CompressDynamicBlock`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressDynamicBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, literalTree, distanceTree] =>
        Ready state statePtr literalTree distanceTree
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, literalTree, distanceTree] =>
        final = effect state statePtr literalTree distanceTree
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressDynamicBlock
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressDynamicBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The tree at `tree` codes `symbol`, one of its first `count`: a length of
1 to 15 bits, the canonical code of the first `count` lengths (bit-reversed,
as `gen_codes` stores it) in the entry, and 16-bit Code and Len cells. Only the symbols a block sends need
this: past `max_code` a tree may hold anything, such as `scan_tree`'s guard
length `0xffff`. -/
def Coded (s : Globals) (tree : Int) (count symbol : Nat) : Prop :=
  symbol < count ∧ 1 ≤ Functional.Huffman.lengthOf s tree symbol ∧
    Functional.Huffman.lengthOf s tree symbol ≤ 15 ∧
    GenCodes.nodeCode s tree (Int.ofNat symbol) =
      Int.ofNat (ZlibFormat.reverseBits
        (ZlibFormat.canonicalCode (Functional.Huffman.lengths s tree count) symbol)
        (Functional.Huffman.lengthOf s tree symbol)) ∧
    0 ≤ GenCodes.treeCode s tree symbol ∧ GenCodes.treeCode s tree symbol < 65536 ∧
    0 ≤ GenBitlen.treeRawLength s tree symbol ∧ GenBitlen.treeRawLength s tree symbol < 65536

/-- Every symbol the block sends is coded: END_BLOCK, the tokens'
literal/length symbols in the literal tree (286 symbols), their distance
symbols in the distance tree (30). -/
def SymbolsCoded (s : Globals) (ltree dtree : Int) (tokens : List DeflateSlow.LzToken) : Prop :=
  Coded s ltree 286 256 ∧
    ∀ token ∈ tokens,
      Coded s ltree 286 (Functional.Huffman.literalSymbol token) ∧
        ∀ length distance, token = .copy length distance →
          Coded s dtree 30 (Functional.Huffman.distanceSymbol distance)

/-- `compress_block` with the dynamic trees: it appends the buffered tokens and
END_BLOCK in the canonical codes of the two trees' lengths (`blockBody`).
Writing into `pending_buf` never overtakes the symbols still to read from
`sym_buf` (`CompressFixedBlock.PrefixFitsSlack`). -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, ltree, dtree] =>
        RegionValid state statePtr DeflateState.size ∧
          ltree = Functional.Huffman.literalTree statePtr ∧
          dtree = Functional.Huffman.distanceTree statePtr ∧
          (∃ tokens, DeflateSlow.BufferedTokens state statePtr tokens ∧
            (∀ token ∈ tokens, token.Valid) ∧
            SymbolsCoded state ltree dtree tokens ∧
            CompressFixedBlock.PrefixFitsSlack state statePtr
              (fun token => (Functional.Huffman.treeTokenBits state ltree dtree token).length)
              tokens (Functional.Huffman.lengthOf state ltree 256)) ∧
          Functional.Output.Room state statePtr
            (Functional.Output.pendingBufSize state statePtr -
              Functional.Output.pendingCount state statePtr).toNat ∧
          Functional.Output.Canonical state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, ltree, dtree] =>
        ∀ tokens, DeflateSlow.BufferedTokens state statePtr tokens →
          Functional.Output.Appends state final statePtr
            (Functional.Huffman.blockBody
              (Functional.Huffman.codeBits (Functional.Huffman.lengths state ltree 286))
              (Functional.Huffman.codeBits (Functional.Huffman.lengths state dtree 30)) tokens)
            (Functional.Output.pendingBufSize state statePtr -
              Functional.Output.pendingCount state statePtr).toNat
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.CompressDynamicBlock
end
