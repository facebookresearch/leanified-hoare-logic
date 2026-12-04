-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Adler32Z

/-!
# Functional models: what the compression strategies produce

A strategy (`deflate_fast`, `deflate_huff`, `deflate_rle`) turns input into
LZ77 tokens and the tokens into deflate blocks. Its contract is stated on the
compressor's cumulative raw-deflate stream (`DeflateSlow.continuation`: every
byte emitted after the two-byte zlib header, then the held bits) and on the
cumulative input it consumed (`DeflateSlow.consumedInput`):

* `TokenBlock`: one block of a stream, compressed (it turns any history into
  that history followed by the expansion of the tokens) or stored (followed
  by given raw bytes);
* `InvWith`, `Inv`: between two calls, the stream is complete blocks that
  decode to `plain`; the symbol buffer holds tokens that expand `plain`; the
  consumed input is that expansion followed by the lookahead; the window
  holds the end of the expansion; the current block's raw bytes are in the
  window from `block_start`; plus the layout and buffer facts the next call
  needs;
* `Sealed`: after a finishing call, the stream is complete blocks, the last
  one final, decoding to the whole consumed input, then fewer than eight
  padding bits;
* `StrategyPost`: the result codes, the consumed input and public output only
  growing, `Inv` again or `Sealed`, and the frame.
-/

open LHL.Bench.Clib.Zlib.TCB
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Codec
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
open LHL.Bench.Clib.Zlib.Constants
open LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional
open LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
/-- `stream` holds one block (final iff `final`) from bit `start` to bit
`finish`: a compressed block that turns any history into that history
followed by the expansion of `tokens`, or, when `raw` is given, a stored block
of `raw`. Which kind zlib picks (the cheapest) is not part of the contract. -/
def TokenBlock (stream : List Nat) (start finish : Nat) (final : Bool)
    (tokens : List LzToken) (raw : Option (List Nat)) : Prop :=
  (∃ kind, kind ≠ BlockKind.stored ∧ ∀ history next,
      expandTokens tokens history = some next →
        Nonempty (EmitsBlock kind final stream start history next finish)) ∨
  (∃ bytes, raw = some bytes ∧ ∀ history,
      Nonempty (EmitsBlock .stored final stream start history (history ++ bytes) finish))

/-- The deflate state's z_stream. -/
def stream (s : Globals) (p : Int) : Int := field s p DeflateState.strm

/-- The compressor's cumulative raw-deflate stream. -/
def emitted (s : Globals) (p : Int) : List Nat := (DeflateSlow.continuation s (stream s p)).bits

/-- The cumulative input, as bytes. -/
def consumed (s : Globals) (p : Int) : List Nat :=
  intsToNats (DeflateSlow.consumedInput s (stream s p))

/-- The caller's whole input buffer (consumed, then `avail_in` more bytes). -/
def inputBuffer (s : Globals) (p : Int) : Int × Int :=
  (DeflateSlow.inputBase s (stream s p),
    ZS.totalIn s (stream s p) + ZS.availIn s (stream s p))

/-- The caller's whole output buffer (written, then `avail_out` more cells). -/
def outputBuffer (s : Globals) (p : Int) : Int × Int :=
  (DeflateSlow.outputBase s (stream s p),
    ZS.totalOut s (stream s p) + ZS.availOut s (stream s p))

/-- The caller's input and output buffers are valid, the input holds bytes, and
both are disjoint from each other and from the compressor's buffers. -/
structure Buffers (s : Globals) (p : Int) : Prop where
  input : RegionValid s (inputBuffer s p).1 (inputBuffer s p).2
  output : RegionValid s (outputBuffer s p).1 (outputBuffer s p).2
  inputBytes : ByteString (region s (inputBuffer s p).1 (inputBuffer s p).2)
  counts : UInt32 (ZS.availIn s (stream s p)) ∧ UInt32 (ZS.availOut s (stream s p)) ∧
    0 ≤ ZS.totalIn s (stream s p) ∧ 0 ≤ ZS.totalOut s (stream s p)
  totals : (inputBuffer s p).2 < 18446744073709551616 ∧
    (outputBuffer s p).2 < 18446744073709551616
  disjoint : PairwiseDisjoint
    [(p, DeflateState.size), (stream s p, ZStream.size),
     (Window.window s p, Window.windowSize s p), (Window.prevBase s p, Window.wSize s p),
     (Window.headBase s p, Window.hashSize s p),
     (Output.pendingBuf s p, Output.pendingBufSize s p),
     inputBuffer s p, outputBuffer s p]

/-- The stream
after the zlib header is `blocks` complete blocks decoding to `plain`; the
symbol buffer holds `tokens`, valid and counted by the frequencies, which
expand `plain` to `plain ++ pendingPlain`; the consumed input is that, then the
lookahead; the window's first `strstart` bytes end the expansion; a block
start inside the window marks `pendingPlain`; the zlib header is out; at most
seven bits are held; and the layout, buffer, dictionary and capacity facts
the strategy relies on. -/
structure InvWith (s : Globals) (p : Int) (plain : List Nat) (blocks : Nat)
    (tokens : List LzToken) (pendingPlain : List Nat) : Prop where
  layout : Stream.DeflateLayout s p
  buffers : Buffers s p
  continuationValid : (DeflateSlow.continuation s (stream s p)).Valid
  history : DeflateSlow.DeflateSemanticTrace.ProducerHistory (emitted s p) 0 []
    (emitted s p).length plain blocks false
  buffered : DeflateSlow.BufferedTokens s p tokens
  tokensValid : ∀ token ∈ tokens, token.Valid
  histogram : Huffman.Histogram s p tokens
  expands : expandTokens tokens plain = some (plain ++ pendingPlain)
  consumed : consumed s p = plain ++ pendingPlain ++ Window.lookaheadBytes s p
  windowTail : 0 ≤ Window.strstart s p ∧
    (Window.strstart s p).toNat ≤ (plain ++ pendingPlain).length ∧
    Window.bytes s p 0 (Window.strstart s p) =
      (plain ++ pendingPlain).drop ((plain ++ pendingPlain).length - (Window.strstart s p).toNat)
  blockStart : Window.strstart s p - Window.blockStart s p = Int.ofNat pendingPlain.length ∧
    (0 ≤ Window.blockStart s p →
      Window.bytes s p (Window.blockStart s p) pendingPlain.length = pendingPlain)
  lookahead : 0 ≤ Window.lookahead s p ∧
    Window.strstart s p + Window.lookahead s p ≤ Window.windowSize s p
  dictionary : Window.ChainsBelow s p (Window.strstart s p)
  insert : 0 ≤ Window.insert s p ∧ Window.insert s p ≤ Window.strstart s p
  wrapped : field s p DeflateState.wrap = 1 ∧
    2 ≤ (DeflateSlow.logicalOutput s (stream s p)).length
  pending : 0 ≤ Output.pendingCount s p ∧
    RegionValid s (Output.pendingOut s p) (Output.pendingCount s p)
  bits : Output.Canonical s p ∧ Output.bitCount s p < 8
  capacity : Huffman.symNext s p < Huffman.symEnd s p
  litBufsize : Huffman.litBufsize s p = 16384
  static : Stream.StaticImage s
  matchFields : UInt32 (Window.prevLength s p) ∧ UInt32 (Window.goodMatch s p) ∧
    UInt32 (Window.niceMatch s p) ∧ UInt32 (Window.maxChain s p) ∧
    UInt32 (Window.maxLazy s p) ∧ 0 ≤ Window.insH s p ∧
    Window.insH s p < Window.hashSize s p

/-- The compressor between two strategy calls. -/
def Inv (s : Globals) (p : Int) : Prop :=
  ∃ plain blocks tokens pendingPlain, InvWith s p plain blocks tokens pendingPlain

/-- After a finishing call: the stream after the zlib header is complete
blocks, the last one final, decoding to the whole consumed input, followed by
fewer than eight zero bits; no bit is held. -/
def Sealed (s : Globals) (p : Int) : Prop :=
  ∃ blocks finish,
    DeflateSlow.DeflateSemanticTrace.ProducerHistory (emitted s p) 0 [] finish
      (consumed s p) blocks true ∧
    finish ≤ (emitted s p).length ∧ (emitted s p).length < finish + 8 ∧
    Output.Aligned s p

/-- The cells a strategy may change: the deflate state and its buffers, the
z_stream, the caller's output buffer, and the arena scratch. -/
def StrategyCells (s : Globals) (p : Int) (index : Nat) : Prop :=
  Span p DeflateState.size index ∨ Span (stream s p) ZStream.size index ∨
    Span (Window.window s p) (Window.windowSize s p) index ∨
    Span (Window.prevBase s p) (Window.wSize s p) index ∨
    Span (Window.headBase s p) (Window.hashSize s p) index ∨
    Span (Output.pendingBuf s p) (Output.pendingBufSize s p) index ∨
    Span (ZS.nextOut s (stream s p)) (ZS.availOut s (stream s p)) index ∨
    ArenaScratch s index

/-- A strategy's precondition: the compressor between two calls, with nothing
pending (`deflate` drains `pending_buf` before it calls a strategy), and a
flush mode of zlib's. -/
def StrategyPre (s : Globals) (p flush : Int) : Prop :=
  Inv s p ∧ Output.pendingCount s p = 0 ∧ Output.pendingOut s p = Output.pendingBuf s p ∧
    Z_NO_FLUSH ≤ flush ∧ flush ≤ Z_BLOCK

/-- A strategy's postcondition: one of the four block states; consumed input
and public output only grow; `need_more` and `block_done` leave the
compressor between two calls again, the finishing results (only under
`Z_FINISH`) seal the stream; only the compressor's cells change. -/
def StrategyPost (before after : Globals) (p flush result : Int) : Prop :=
  (result = DeflateState.needMore ∨ result = DeflateState.blockDone ∨
    result = DeflateState.finishStarted ∨ result = DeflateState.finishDone) ∧
  stream after p = stream before p ∧
  (∃ more, consumed after p = consumed before p ++ more) ∧
  (∃ more, DeflateSlow.publicOutput after (stream after p) =
    DeflateSlow.publicOutput before (stream before p) ++ more) ∧
  ((result = DeflateState.needMore ∨ result = DeflateState.blockDone) → Inv after p) ∧
  ((result = DeflateState.finishStarted ∨ result = DeflateState.finishDone) →
    flush = Z_FINISH ∧ Sealed after p) ∧
  MemOnly before after (StrategyCells before p)

/-! ## `_tr_flush_block` -/

/-- What `_tr_flush_block` needs: the state block and `pending_buf` (with the
default `lit_bufsize`, 16384, and `sym_buf` a quarter in) valid and disjoint;
buffered tokens, valid, at most `lit_bufsize - 1` of them, counted by the
frequencies; nothing pending and at most seven bits held; `last` a flag; the
stored candidate (`buf`, `stored_len`), if any, valid and apart from the
output, and either shorter than 64 KiB or at a positive level with the static
cost counter zero (as `init_block` leaves it; `_tr_flush_block` then stores
only when `stored_len + 4 ≤ static_lenb`, which keeps it below 64 KiB); a
level and strategy of zlib's (level 0 only with a stored candidate); the
read-only tables; and the arena scratch apart from everything. -/
structure FlushBlockReady (s : Globals) (p buf storedLen last : Int) : Prop where
  block : RegionValid s p DeflateState.size
  litBufsize : Huffman.litBufsize s p = 16384
  pendingBufSize : Output.pendingBufSize s p = 4 * Huffman.litBufsize s p
  symBuf : Huffman.symBuf s p = Output.pendingBuf s p + Huffman.litBufsize s p
  pendingRegion : RegionValid s (Output.pendingBuf s p) (Output.pendingBufSize s p)
  pendingApart : Disjoint p DeflateState.size (Output.pendingBuf s p) (Output.pendingBufSize s p)
  tokens : ∃ tokens, DeflateSlow.BufferedTokens s p tokens ∧ (∀ token ∈ tokens, token.Valid) ∧
    Huffman.Histogram s p tokens ∧ tokens.length ≤ 16383
  nothingPending : Output.pendingCount s p = 0
  bits : Output.Canonical s p ∧ Output.bitCount s p < 8
  lastFlag : last = 0 ∨ last = 1
  stored : buf ≠ 0 →
    0 ≤ storedLen ∧
      (storedLen + 7 < 65536 ∨ (field s p DeflateState.level ≠ 0 ∧ Huffman.staticLen s p = 0)) ∧
      RegionValid s buf storedLen ∧
      Disjoint buf storedLen (Output.pendingBuf s p) (Output.pendingBufSize s p) ∧
      Disjoint buf storedLen p DeflateState.size
  levelZero : field s p DeflateState.level = 0 → buf ≠ 0
  params : 0 ≤ field s p DeflateState.level ∧ field s p DeflateState.level ≤ 9 ∧
    0 ≤ field s p DeflateState.strategy ∧ field s p DeflateState.strategy ≤ Z_FIXED
  static : Stream.StaticImage s
  arena : GenBitlen.ArenaReady s ∧ arenaMark s + 16 ≤ s.vars "mem_cap" ∧
    Disjoint (arenaMark s) 16 p DeflateState.size ∧
    Disjoint (arenaMark s) 16 (Output.pendingBuf s p) (Output.pendingBufSize s p) ∧
    (buf ≠ 0 → Disjoint (arenaMark s) 16 buf storedLen)

/-- `_tr_flush_block`'s result: the emitted stream gained one block for the
buffered tokens (`TokenBlock`, final iff `last`; stored only when there is a
stored candidate), ending at `finish`; a last block is followed by the zero
bits to the byte boundary and nothing is held; the block statistics are
reset; only the trees, the statistics, the output and the arena scratch
changed. -/
def BlockFlushed (before after : Globals) (p buf storedLen last : Int) : Prop :=
  (∀ tokens, DeflateSlow.BufferedTokens before p tokens →
    ∃ finish,
      TokenBlock (Output.bits after p) (Output.bits before p).length finish (last ≠ 0) tokens
          (if buf = 0 then none
            else some (bytesNat ((region before buf storedLen).map lowByte))) ∧
        (Output.bits before p).length ≤ finish ∧ finish ≤ (Output.bits after p).length ∧
        (Output.bits before p) <+: (Output.bits after p) ∧
        (last = 0 → finish = (Output.bits after p).length) ∧
        (last ≠ 0 → (Output.bits after p).length < finish + 8 ∧ Output.Aligned after p)) ∧
  Output.Canonical after p ∧ ByteString (Output.buffered after p) ∧
  Huffman.FreshBlock after p ∧
  MemOnly before after (fun index =>
    Huffman.TreeCells p index ∨ Huffman.BlockStatCells p index ∨
      Output.Touched before p (Output.pendingBufSize before p).toNat index ∨
      ArenaScratch before index)

/-! ## `fill_window` -/

/-- What `fill_window` needs: the deflate layout, the caller's input valid,
bytes and disjoint from the compressor's buffers, a lookahead short of
`MIN_LOOKAHEAD`, and the dictionary below `strstart`. -/
structure FillReady (s : Globals) (p : Int) : Prop where
  layout : Stream.DeflateLayout s p
  input : RegionValid s (ZS.nextIn s (stream s p)) (ZS.availIn s (stream s p))
  inputBytes : ByteString (ZS.input s (stream s p))
  counts : UInt32 (ZS.availIn s (stream s p)) ∧ 0 ≤ ZS.totalIn s (stream s p) ∧
    ZS.totalIn s (stream s p) + ZS.availIn s (stream s p) < 18446744073709551616
  disjoint : PairwiseDisjoint
    [(p, DeflateState.size), (stream s p, ZStream.size),
     (Window.window s p, Window.windowSize s p), (Window.prevBase s p, Window.wSize s p),
     (Window.headBase s p, Window.hashSize s p),
     (Output.pendingBuf s p, Output.pendingBufSize s p),
     (ZS.nextIn s (stream s p), ZS.availIn s (stream s p))]
  adler : field s p DeflateState.wrap = 1 →
    (Adler32Z.decodedSums (ZS.adler s (stream s p))).1 < 65521 ∧
      (Adler32Z.decodedSums (ZS.adler s (stream s p))).2 < 65521
  window : 0 ≤ Window.strstart s p ∧ 0 ≤ Window.lookahead s p ∧
    Window.lookahead s p < 262 ∧
    Window.strstart s p + Window.lookahead s p ≤ Window.windowSize s p
  insert : 0 ≤ Window.insert s p ∧ Window.insert s p ≤ Window.strstart s p
  highWater : 0 ≤ Window.highWater s p ∧ Window.highWater s p ≤ Window.windowSize s p
  dictionary : Window.ChainsBelow s p (Window.strstart s p)
  hash : 0 ≤ Window.insH s p ∧ Window.insH s p < Window.hashSize s p

/-- The cells `fill_window` may change: the window, the dictionary, the
position fields and the input fields of the z_stream. -/
def FillCells (s : Globals) (p : Int) (index : Nat) : Prop :=
  Span (Window.window s p) (Window.windowSize s p) index ∨
    Span (Window.prevBase s p) (Window.wSize s p) index ∨
    Span (Window.headBase s p) (Window.hashSize s p) index ∨
    At (p + DeflateState.strstart) index ∨ At (p + DeflateState.blockStart) index ∨
    At (p + DeflateState.matchStart) index ∨ At (p + DeflateState.insert) index ∨
    At (p + DeflateState.lookahead) index ∨ At (p + DeflateState.insH) index ∨
    At (p + DeflateState.highWater) index ∨
    At (stream s p + ZStream.nextIn) index ∨ At (stream s p + ZStream.availIn) index ∨
    At (stream s p + ZStream.totalIn) index ∨ At (stream s p + ZStream.adler) index

/-- `fill_window`'s result: if `strstart` reached `w_size + MAX_DIST`, the
window slid down by `w_size` (positions, block start and dictionary with it);
then input was read (`read`, a prefix of the input) after the lookahead, until
the lookahead reaches `MIN_LOOKAHEAD` or the input runs out; `total_in` and,
for a zlib stream that read something, the Adler-32 checksum cover it (a call
that reads nothing leaves the checksum as it was, packed or not); the
dictionary stays below `strstart`, and `MIN_LOOKAHEAD` positions remain after
it. -/
def Filled (before after : Globals) (p : Int) : Prop :=
  ∃ slide : Int, ∃ read : List Int,
    (slide = 0 ∨ slide = Window.wSize before p) ∧
    (slide = Window.wSize before p ↔
      Window.wSize before p + Window.maxDist before p ≤ Window.strstart before p) ∧
    ZS.input before (stream before p) = read ++ ZS.input after (stream before p) ∧
    ZS.nextIn after (stream before p) = ZS.nextIn before (stream before p) + read.length ∧
    ZS.availIn after (stream before p) = ZS.availIn before (stream before p) - read.length ∧
    ZS.totalIn after (stream before p) = ZS.totalIn before (stream before p) + read.length ∧
    (field before p DeflateState.wrap = 1 → read ≠ [] →
      ZS.adler after (stream before p) =
        Adler32Z.packSums (ZlibFormat.adlerSums
          (Adler32Z.decodedSums (ZS.adler before (stream before p))) (bytesNat read))) ∧
    (field before p DeflateState.wrap ≠ 1 ∨ read = [] →
      ZS.adler after (stream before p) = ZS.adler before (stream before p)) ∧
    Window.strstart after p = Window.strstart before p - slide ∧
    Window.blockStart after p = Window.blockStart before p - slide ∧
    Window.lookahead after p = Window.lookahead before p + read.length ∧
    Window.data after p = (Window.data before p).drop slide.toNat ++ bytesNat read ∧
    (262 ≤ Window.lookahead after p ∨ ZS.availIn after (stream before p) = 0) ∧
    Window.strstart after p + 262 ≤ Window.windowSize after p ∧
    Window.ChainsBelow after p (Window.strstart after p) ∧
    0 ≤ Window.insert after p ∧ Window.insert after p ≤ Window.strstart after p ∧
    0 ≤ Window.highWater after p ∧ Window.highWater after p ≤ Window.windowSize after p ∧
    0 ≤ Window.insH after p ∧ Window.insH after p < Window.hashSize after p ∧
    MemOnly before after (FillCells before p)

end LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Codec
