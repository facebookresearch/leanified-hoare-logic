-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrTally
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Huffman

/-!
# `tr_tally`: contract

The contract of `TrTally`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrTally
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, distanceArg, literal] => Ready state statePtr distanceArg literal
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, distanceArg, literal] =>
        let expected := effect state statePtr distanceArg literal
        result = expected.1 ∧ final = expected.2
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := ReturnSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrTally
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrTally
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `_tr_tally(s, dist, lc)` appends the token `tallyToken dist lc` to the
symbol buffer and counts its symbols (the frequencies stay the buffer's
histogram, a copy also counts as a match); it returns 1 exactly when the
buffer is then full. The frequency cells stay 16-bit (zlib's `ush` counts),
which `_tr_flush_block` needs of a block too long to store. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, dist, lc] =>
        RegionValid state statePtr DeflateState.size ∧
          (∃ tokens, DeflateSlow.BufferedTokens state statePtr tokens ∧
            Functional.Huffman.Histogram state statePtr tokens) ∧
          0 ≤ Functional.Huffman.symNext state statePtr ∧
          Functional.Huffman.symNext state statePtr < Functional.Huffman.symEnd state statePtr ∧
          Functional.Huffman.symEnd state statePtr < 4294967296 ∧
          RegionValid state (Functional.Huffman.symBuf state statePtr)
            (Functional.Huffman.symNext state statePtr + 3) ∧
          Disjoint (Functional.Huffman.symBuf state statePtr)
            (Functional.Huffman.symNext state statePtr + 3) statePtr DeflateState.size ∧
          0 ≤ lc ∧ lc < 256 ∧ 0 ≤ dist ∧ dist ≤ 32768 ∧
          (∀ symbol, symbol < 286 →
            Functional.Huffman.freq state (Functional.Huffman.literalTree statePtr) symbol < 65535) ∧
          (∀ symbol, symbol < 30 →
            Functional.Huffman.freq state (Functional.Huffman.distanceTree statePtr) symbol < 65535) ∧
          0 ≤ Functional.Huffman.matchCount state statePtr ∧
          Functional.Huffman.matchCount state statePtr + 1 < 4294967296
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, dist, lc] =>
        let token := Functional.Huffman.tallyToken dist lc
        (∀ tokens, DeflateSlow.BufferedTokens state statePtr tokens →
            Functional.Huffman.Histogram state statePtr tokens →
            DeflateSlow.BufferedTokens final statePtr (tokens ++ [token]) ∧
              Functional.Huffman.Histogram final statePtr (tokens ++ [token])) ∧
          Functional.Huffman.matchCount final statePtr =
            Functional.Huffman.matchCount state statePtr + (if dist = 0 then 0 else 1) ∧
          ((result = 1 ∧ Functional.Huffman.symNext final statePtr =
              Functional.Huffman.symEnd state statePtr) ∨
            (result = 0 ∧ Functional.Huffman.symNext final statePtr ≠
              Functional.Huffman.symEnd state statePtr)) ∧
          Functional.MemOnly state final (fun index =>
            Functional.Span (Functional.Huffman.symBuf state statePtr +
                Functional.Huffman.symNext state statePtr) 3 index ∨
              Functional.At (statePtr + DeflateState.symNext) index ∨
              Functional.At (statePtr + DeflateState.matchesField) index ∨
              Functional.Huffman.FreqCell (Functional.Huffman.literalTree statePtr) 286 index ∨
              Functional.Huffman.FreqCell (Functional.Huffman.distanceTree statePtr) 30 index) ∧
          ((GenBitlen.RawFrequenciesNormalized state (Functional.Huffman.literalTree statePtr) 285 ∧
              GenBitlen.RawFrequenciesNormalized state
                (Functional.Huffman.distanceTree statePtr) 29) →
            GenBitlen.RawFrequenciesNormalized final (Functional.Huffman.literalTree statePtr) 285 ∧
              GenBitlen.RawFrequenciesNormalized final
                (Functional.Huffman.distanceTree statePtr) 29)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrTally
end
