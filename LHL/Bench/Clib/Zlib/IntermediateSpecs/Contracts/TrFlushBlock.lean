-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrFlushBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Codec

/-!
# `tr_flush_block`: contract

The contract of `TrFlushBlock`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, buf, storedLen, last] =>
        Ready state statePtr buf storedLen last
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, buf, storedLen, last] =>
        Plan state statePtr buf storedLen last final
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- What the tree builds and the emitters need of `_tr_flush_block`'s caller
beyond `FlushBlockReady`: the state block below the arena (`build_tree`'s
`UserRegion`); the bit-length frequencies zero (`init_block` leaves them so,
and only `build_bl_tree`'s scans count into them, so that the scans' 16-bit
counts do not wrap); for a stored candidate that may exceed a stored block,
the 16-bit frequency cells normalized (`build_tree`'s cost accounting, which
bounds `static_len`) and the stored length a 32-bit count (so that
`stored_len + 4` does not wrap); and the pending buffer above the static image,
which the dynamic header reads after the block type bits went into it. -/
structure FlushTreesReady (s : Globals) (p buf storedLen : Int) : Prop where
  user : GenBitlen.UserRegion s p DeflateState.size
  blFresh : ∀ symbol, symbol < 19 →
    Functional.Huffman.freq s (Functional.Huffman.bitLengthTree p) symbol = 0
  rawFreqs : buf ≠ 0 → ¬ storedLen + 7 < 65536 →
    GenBitlen.RawFrequenciesNormalized s (Functional.Huffman.literalTree p) 285 ∧
      GenBitlen.RawFrequenciesNormalized s (Functional.Huffman.distanceTree p) 29 ∧
      storedLen < 4294967296
  pendingUser : LHL.Bench.Clib.Zlib.StaticMemory.firstFree ≤ Functional.Output.pendingBuf s p

/-- `_tr_flush_block(s, buf, stored_len, last)` emits one block for the
buffered tokens, final iff `last` (`Codec.BlockFlushed`): a compressed block
(fixed or dynamic codes) or, given a stored candidate, possibly a stored
block of it; it then starts an empty block. The bytes it leaves pending, which
`flush_pending` then drains, leave two cells of `pending_buf` free. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, buf, storedLen, last] =>
        Functional.Codec.FlushBlockReady state statePtr buf storedLen last ∧
          FlushTreesReady state statePtr buf storedLen
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, buf, storedLen, last] =>
        Functional.Codec.BlockFlushed state final statePtr buf storedLen last ∧
          0 ≤ Functional.Output.pendingCount final statePtr ∧
          Functional.Output.pendingCount final statePtr + 2 ≤
            Functional.Output.pendingBufSize final statePtr
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrFlushBlock
end
