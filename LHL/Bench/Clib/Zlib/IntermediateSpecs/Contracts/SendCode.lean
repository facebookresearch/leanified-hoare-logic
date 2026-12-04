-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.SendCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Huffman

/-!
# `send_code`: contract

The contract of `SendCode`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendCode
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendCode
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SendCode
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `send_code(s, c, tree)` appends the codeword the tree entry of symbol `c`
holds (its `Len` bits of `Code`) to the emitted stream. The entry's two cells
hold 16-bit values, as the C `ush` fields do: -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, symbol, tree] =>
        Functional.Output.Room state statePtr 2 ∧ Functional.Output.Canonical state statePtr ∧
          0 ≤ symbol ∧ RegionValid state (tree + 2 * symbol) 2 ∧
          0 ≤ GenCodes.treeCode state tree symbol ∧ GenCodes.treeCode state tree symbol < 65536 ∧
          0 ≤ GenBitlen.treeRawLength state tree symbol ∧
          GenBitlen.treeRawLength state tree symbol < 65536 ∧
          Functional.Huffman.lengthOf state tree symbol.toNat ≤ 15 ∧
          GenCodes.nodeCode state tree symbol <
            2 ^ Functional.Huffman.lengthOf state tree symbol.toNat
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, symbol, tree] =>
        Functional.Output.Appends state final statePtr
          (Functional.Huffman.entryBits state tree symbol.toNat) 2
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SendCode
end
