-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateHuff
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Codec

/-!
# `deflate_huff`: contract

The contract of `DeflateHuff`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] => DeflateHuff.StrategyReady state statePtr flush ∧
        PutByte.cell state (statePtr + DeflateState.matchesField) = 0 ∧
        HuffSafety (entered state statePtr flush) statePtr flush
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, flush] => DeflateStored.StrategyPost state final statePtr flush result ∧
        PutByte.cell final (statePtr + DeflateState.matchesField) = 0 ∧
        UnchangedOutside state final statePtr
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def exactContract : Contract :=
  ReturnSpec.toContractFrame exactSpec ["block_buf", "block_full", "flush", "running", "state_ptr", "stored_len", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The eight regions of a compressing stream (`Codec.Buffers.disjoint`): the state
block, the z_stream, the window, `prev`, `head`, `pending_buf`, and the caller's
input and output buffers. -/
def streamRegions (s : Globals) (p : Int) : List (Int × Int) :=
  [(p, DeflateState.size), (Functional.Codec.stream s p, ZStream.size),
   (Functional.Window.window s p, Functional.Window.windowSize s p),
   (Functional.Window.prevBase s p, Functional.Window.wSize s p),
   (Functional.Window.headBase s p, Functional.Window.hashSize s p),
   (Functional.Output.pendingBuf s p, Functional.Output.pendingBufSize s p),
   Functional.Codec.inputBuffer s p, Functional.Codec.outputBuffer s p]

/-- What a strategy needs beyond `Codec.StrategyPre`, facts zlib keeps between
two calls that `Codec.Inv` does not state: a nonzero level (`deflate` sends
level 0 to `deflate_stored`, and `_tr_flush_block` needs a stored candidate at
level 0); the window's data are bytes (`_tr_tally` takes a byte); the high
water mark and the Adler-32 sums in range (`fill_window`'s precondition); the
arena ready, its scratch cells apart from the stream's regions
(`_tr_flush_block`'s precondition, and what it may change); every region above
the read-only tables (which the strategy must keep); the match count in range
(`_tr_tally`'s precondition); the static cost counter zero, as `init_block`
leaves it after each block (`_tr_flush_block` then stores a block only when it
is shorter than 64 KiB); the state block below the arena and the bit-length
frequencies zero, as `init_block` leaves them (`_tr_flush_block`'s
`FlushTreesReady`). -/
structure FunReady (s : Globals) (p : Int) : Prop where
  level : Functional.field s p DeflateState.level ≠ 0
  windowBytes : ByteString (region s (Functional.Window.window s p)
    (Functional.Window.strstart s p + Functional.Window.lookahead s p))
  highWater : 0 ≤ Functional.Window.highWater s p ∧
    Functional.Window.highWater s p ≤ Functional.Window.windowSize s p
  adler : (Adler32Z.decodedSums (Functional.ZS.adler s (Functional.Codec.stream s p))).1 < 65521 ∧
    (Adler32Z.decodedSums (Functional.ZS.adler s (Functional.Codec.stream s p))).2 < 65521
  arena : GenBitlen.ArenaReady s ∧ Functional.arenaMark s + 16 ≤ s.vars "mem_cap"
  arenaApart : ∀ r ∈ streamRegions s p, Disjoint (Functional.arenaMark s) 16 r.1 r.2
  aboveTables : ∀ r ∈ streamRegions s p, StaticMemory.firstFree ≤ r.1
  matchCount : 0 ≤ Functional.Huffman.matchCount s p ∧
    Functional.Huffman.matchCount s p + 1 < 4294967296
  staticLen : Functional.Huffman.staticLen s p = 0
  user : GenBitlen.UserRegion s p DeflateState.size
  blFresh : ∀ symbol, symbol < 19 →
    Functional.Huffman.freq s (Functional.Huffman.bitLengthTree p) symbol = 0

/-- The strategy turns input into deflate blocks: on return the stream it has
emitted after the zlib header still decodes to a prefix of the input it has
consumed, the rest being buffered tokens and lookahead (`Codec.Inv`), or,
when it finished, to all of it (`Codec.Sealed`).

Beyond `Codec.StrategyPre` it needs `FunReady` and, the block being stored
from the window when it is cheaper, a current block of at most one byte per
buffered symbol (as every block `deflate_huff` itself starts): then a stored
candidate is shorter than 64 KiB. A call that leaves the compressor between two
calls leaves both again, for the next call. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] => Functional.Codec.StrategyPre state statePtr flush ∧
        FunReady state statePtr ∧
        3 * (Functional.Window.strstart state statePtr -
            Functional.Window.blockStart state statePtr) ≤
          Functional.Huffman.symNext state statePtr
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, flush] => Functional.Codec.StrategyPost state final statePtr flush result ∧
        ((result = DeflateState.needMore ∨ result = DeflateState.blockDone) →
          FunReady final statePtr ∧
          3 * (Functional.Window.strstart final statePtr -
              Functional.Window.blockStart final statePtr) ≤
            Functional.Huffman.symNext final statePtr)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateHuff
end
