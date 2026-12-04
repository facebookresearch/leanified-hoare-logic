-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateHuff
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateRle
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Codec
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.DeflateHuff

/-!
# `deflate_rle`: contract

The contract of `DeflateRle`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateRle
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] => DeflateHuff.StrategyReady state statePtr flush ∧
        RleSafety (entered state statePtr flush) statePtr flush
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, flush] =>
        DeflateStored.StrategyPost state final statePtr flush result ∧
          MatchBound final statePtr ∧
          UnchangedOutside state final statePtr
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def exactContract : Contract :=
  ReturnSpec.toContractFrame exactSpec ["block_buf", "block_full", "flush", "previous", "running", "scan", "scanning", "state_ptr", "stored_len", "strend", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateRle
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateRle
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The literal/length and distance frequency cells hold 16-bit values (zlib's
`ush` counts): `_tr_flush_block` needs it of a block that may be too long to
store (`FlushTreesReady.rawFreqs`), which `deflate_rle` and `deflate_fast` can
reach, a copy covering up to 258 bytes. -/
def FreqsNormalized (s : Globals) (p : Int) : Prop :=
  GenBitlen.RawFrequenciesNormalized s (Functional.Huffman.literalTree p) 285 ∧
    GenBitlen.RawFrequenciesNormalized s (Functional.Huffman.distanceTree p) 29

/-- The block's match count (`s->matches`) is at most its symbol count: each
buffered copy took three cells of the symbol buffer. `_tr_tally` needs the
count below `2^32 - 1` for each copy it adds. And the frequency cells are
16-bit (`FreqsNormalized`). -/
def CountBound (s : Globals) (p : Int) : Prop :=
  Functional.Huffman.matchCount s p ≤ Functional.Huffman.symNext s p ∧ FreqsNormalized s p

/-- The strategy turns input into deflate blocks: on return the stream it has
emitted after the zlib header still decodes to a prefix of the input it has
consumed, the rest being buffered tokens and lookahead (`Codec.Inv`), or,
when it finished, to all of it (`Codec.Sealed`).

Beyond `Codec.StrategyPre` it needs `DeflateHuff.FunReady` and at most one
match per buffered symbol (`CountBound`); a call that leaves the compressor
between two calls leaves both again, for the next call. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] => Functional.Codec.StrategyPre state statePtr flush ∧
        DeflateHuff.FunReady state statePtr ∧ CountBound state statePtr
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, flush] => Functional.Codec.StrategyPost state final statePtr flush result ∧
        ((result = DeflateState.needMore ∨ result = DeflateState.blockDone) →
          DeflateHuff.FunReady final statePtr ∧ CountBound final statePtr)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateRle
end
