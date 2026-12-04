-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Huffman

/-!
# `send_tree`: contract

The contract of `SendTree`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendTree
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The bit-length tree's `Len` cells, and the `Code` cells of the symbols that
have a code, hold C `ush` values: what `send_all_trees` and `send_code` send
(`TreeCodes` speaks of their 16-bit values only). -/
def BitLengthCells16 (state : Globals) (statePtr : Int) : Prop :=
  ∀ symbol : Nat, symbol < 19 →
    0 ≤ GenBitlen.treeRawLength state (Functional.Huffman.bitLengthTree statePtr) symbol ∧
      GenBitlen.treeRawLength state (Functional.Huffman.bitLengthTree statePtr) symbol < 65536 ∧
      (Functional.Huffman.lengthOf state (Functional.Huffman.bitLengthTree statePtr) symbol ≠ 0 →
        0 ≤ GenCodes.treeCode state (Functional.Huffman.bitLengthTree statePtr) symbol ∧
          GenCodes.treeCode state (Functional.Huffman.bitLengthTree statePtr) symbol < 65536)

/-- Every code-length symbol the tree's lengths are sent with has a code: its
length in the bit-length tree is not zero (`build_bl_tree` gives every symbol
`scan_tree` counted a length). -/
def RunsCoded (state : Globals) (statePtr tree maxCode : Int) : Prop :=
  ∀ run ∈ Functional.Huffman.lengthRuns
      (Functional.Huffman.lengths state tree (maxCode.toNat + 1)),
    Functional.Huffman.lengthOf state (Functional.Huffman.bitLengthTree statePtr) run.1 ≠ 0

/-- `send_tree(s, tree, max_code)` appends the tree's code lengths, run-length
encoded as `scan_tree` counted them (`lengthRuns`), in the bit-length tree's
codes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, tree, maxCode] =>
        Functional.Huffman.CodeLengths state statePtr tree maxCode ∧
          Functional.Huffman.lengthOf state tree (maxCode.toNat + 1) = 65535 ∧
          Functional.Huffman.TreeCodes state (Functional.Huffman.bitLengthTree statePtr) 19 ∧
          (∀ symbol, symbol < 19 →
            Functional.Huffman.lengthOf state (Functional.Huffman.bitLengthTree statePtr) symbol ≤ 7) ∧
          Functional.Output.Room state statePtr (2 * maxCode.toNat + 4) ∧
          Functional.Output.Canonical state statePtr ∧
          BitLengthCells16 state statePtr ∧ RunsCoded state statePtr tree maxCode
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, tree, maxCode] =>
        Functional.Output.Appends state final statePtr
          ((Functional.Huffman.lengthRuns
              (Functional.Huffman.lengths state tree (maxCode.toNat + 1))).flatMap
            (Functional.Huffman.runBits (Functional.Huffman.codeBits
              (Functional.Huffman.lengths state (Functional.Huffman.bitLengthTree statePtr) 19))))
          (2 * maxCode.toNat + 4)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendTree
end
