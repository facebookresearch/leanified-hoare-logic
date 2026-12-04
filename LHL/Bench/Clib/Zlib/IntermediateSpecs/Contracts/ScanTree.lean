-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.ScanTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Huffman

/-!
# `scan_tree`: contract

The contract of `ScanTree`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ScanTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, tree, maxCode] => Ready state statePtr tree maxCode
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, tree, maxCode] => final = effect state statePtr tree maxCode
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ScanTree
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.ScanTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `scan_tree(s, tree, max_code)` counts, in the bit-length tree's
frequencies, the code-length symbols the tree's lengths will be sent with
(`lengthRuns`), and marks the end of the lengths (`Len` of entry
`max_code + 1` set to `0xffff`); nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, tree, maxCode] =>
        Functional.Huffman.CodeLengths state statePtr tree maxCode ∧
          ∀ symbol, symbol < 19 →
            Functional.Huffman.freq state (Functional.Huffman.bitLengthTree statePtr) symbol +
              (maxCode.toNat + 1) < 65536
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, tree, maxCode] =>
        let runs := Functional.Huffman.lengthRuns
          (Functional.Huffman.lengths state tree (maxCode.toNat + 1))
        (∀ symbol, symbol < 19 →
            Functional.Huffman.freq final (Functional.Huffman.bitLengthTree statePtr) symbol =
              Functional.Huffman.freq state (Functional.Huffman.bitLengthTree statePtr) symbol +
                Functional.Huffman.runUses runs symbol) ∧
          Functional.Huffman.lengthOf final tree (maxCode.toNat + 1) = 65535 ∧
          Functional.MemOnly state final (fun index =>
            Functional.Huffman.FreqCell (Functional.Huffman.bitLengthTree statePtr) 19 index ∨
              Functional.At (tree + 2 * (maxCode + 1) + 1) index)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.ScanTree
end
