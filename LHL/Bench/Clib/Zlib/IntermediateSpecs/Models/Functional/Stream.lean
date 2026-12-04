-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Huffman
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Window

/-!
# Functional models: stream states

The `z_stream` a caller holds and the `deflate_state` or `inflate_state` it
points to, seen as the stream zlib documents (`zlib.h`):

* `DeflateLive`, `InflateLive`: what `deflateStateCheck` and
  `inflateStateCheck` recognize, a stream initialized and not ended;
* `DeflateLayout`: a deflate state as `deflateInit2` allocates it, its
  parameters consistent and its buffers valid and disjoint;
* `MatchReset`: the dictionary empty and the match state at the start of a
  stream, with the level's parameters (`lm_init`);
* `DeflateReset`: a deflate stream at the start of a new stream, its
  allocation kept (`deflateResetKeep`);
* `deflateParams`, `DeflateInitOutcome`: `deflateInit2`'s parameter check and
  outcome;
* `InflateReset`, `inflateWindowParams`, `InflateInitOutcome`: the same for
  inflate.
-/

open LHL.Bench.Clib.Zlib.TCB
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Stream
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
open LHL.Bench.Clib.Zlib.Constants
open LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional
/-! ## Liveness -/

/-- The z_stream at `strm` holds an allocator pair and a state pointer that
points back to it. -/
def Attached (s : Globals) (strm stateStrmOffset : Int) : Prop :=
  strm ≠ 0 ∧ field s strm ZStream.zalloc ≠ 0 ∧ field s strm ZStream.zfree ≠ 0 ∧
    ZS.statePtr s strm ≠ 0 ∧ field s (ZS.statePtr s strm) stateStrmOffset = strm

/-- A live deflate stream: attached, and its status one of zlib's three. -/
def DeflateLive (s : Globals) (strm : Int) : Prop :=
  Attached s strm DeflateState.strm ∧
    (field s (ZS.statePtr s strm) DeflateState.status = DeflateState.INIT_STATE ∨
      field s (ZS.statePtr s strm) DeflateState.status = DeflateState.BUSY_STATE ∨
      field s (ZS.statePtr s strm) DeflateState.status = DeflateState.FINISH_STATE)

/-- A live inflate stream: attached, and its mode one of `inflate`'s. -/
def InflateLive (s : Globals) (strm : Int) : Prop :=
  Attached s strm InflateState.strm ∧
    InflateState.HEAD ≤ field s (ZS.statePtr s strm) InflateState.mode ∧
    field s (ZS.statePtr s strm) InflateState.mode ≤ InflateState.SYNC

/-- What a state check may read: the z_stream, and the state it points to when
the allocators are set. -/
def Readable (s : Globals) (strm stateSize : Int) : Prop :=
  strm = 0 ∨
    (RegionValid s strm ZStream.size ∧
      (field s strm ZStream.zalloc = 0 ∨ field s strm ZStream.zfree = 0 ∨
        ZS.statePtr s strm = 0 ∨ RegionValid s (ZS.statePtr s strm) stateSize))

/-! ## The deflate state -/

/-- zlib's configuration table (`deflate.c`): per level, `good_length`,
`max_lazy`, `nice_length`, `max_chain`. -/
def configTable : List (Nat × Nat × Nat × Nat) :=
  [(0, 0, 0, 0), (4, 4, 8, 4), (4, 5, 16, 8), (4, 6, 32, 32), (4, 4, 16, 16),
   (8, 16, 32, 32), (8, 16, 128, 128), (8, 32, 128, 256), (32, 128, 258, 1024),
   (32, 258, 258, 4096)]

/-- The read-only tables are in memory (`StaticMemory.image`). -/
def StaticImage (s : Globals) : Prop :=
  (memory s).take StaticMemory.image.length = StaticMemory.image

/-- A live stream's z_stream and state block are valid and disjoint. -/
def LiveBlocks (state : Globals) (strm stateSize : Int) : Prop :=
  RegionValid state strm ZStream.size ∧
    RegionValid state (ZS.statePtr state strm) stateSize ∧
    Disjoint strm ZStream.size (ZS.statePtr state strm) stateSize

/-- What `lm_init` needs beyond a live stream: the head table valid, beside the
state block and above the read-only tables, and a level of the
configuration table, whose image is in memory. -/
def MatchReady (state : Globals) (statePtr : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧
    RegionValid state (Window.headBase state statePtr)
      (Window.hashSize state statePtr) ∧
    1 ≤ Window.hashSize state statePtr ∧
    UInt32 (Window.hashSize state statePtr) ∧
    UInt32 (Window.wSize state statePtr) ∧
    Disjoint statePtr DeflateState.size (Window.headBase state statePtr)
      (Window.hashSize state statePtr) ∧
    StaticMemory.firstFree ≤ Window.headBase state statePtr ∧
    StaticMemory.firstFree ≤ statePtr ∧
    0 ≤ field state statePtr DeflateState.level ∧
    field state statePtr DeflateState.level ≤ 9 ∧
    StaticImage state

/-- A deflate state as `deflateInit2` builds it: the state block, the
z_stream, the window (`2 * w_size` cells), `prev` (`w_size`), `head`
(`hash_size`) and `pending_buf` (`4 * lit_bufsize`) valid and pairwise
disjoint; the sizes, masks and shift consistent with `w_bits` and the hash
width; `sym_buf` a quarter into `pending_buf`. -/
structure DeflateLayout (s : Globals) (p : Int) : Prop where
  block : RegionValid s p DeflateState.size
  stream : RegionValid s (field s p DeflateState.strm) ZStream.size
  backLink : ZS.statePtr s (field s p DeflateState.strm) = p
  wBits : 9 ≤ field s p DeflateState.wBits ∧ field s p DeflateState.wBits ≤ 15
  wSize : Window.wSize s p = 2 ^ (field s p DeflateState.wBits).toNat
  wMask : Window.wMask s p = Window.wSize s p - 1
  windowSize : Window.windowSize s p = 2 * Window.wSize s p
  hashBits : 8 ≤ field s p DeflateState.hashBits ∧ field s p DeflateState.hashBits ≤ 16
  hashSize : Window.hashSize s p = 2 ^ (field s p DeflateState.hashBits).toNat
  hashMask : Window.hashMask s p = Window.hashSize s p - 1
  hashShift : Window.hashShift s p = (field s p DeflateState.hashBits + 2) / 3
  litBufsize : Huffman.litBufsize s p = 2 ^ ((field s p DeflateState.hashBits).toNat - 1)
  pendingBufSize : Output.pendingBufSize s p = 4 * Huffman.litBufsize s p
  symBuf : Huffman.symBuf s p = Output.pendingBuf s p + Huffman.litBufsize s p
  symEnd : Huffman.symEnd s p = 3 * (Huffman.litBufsize s p - 1)
  windowRegion : RegionValid s (Window.window s p) (Window.windowSize s p)
  prevRegion : RegionValid s (Window.prevBase s p) (Window.wSize s p)
  headRegion : RegionValid s (Window.headBase s p) (Window.hashSize s p)
  pendingRegion : RegionValid s (Output.pendingBuf s p) (Output.pendingBufSize s p)
  disjoint : PairwiseDisjoint
    [(p, DeflateState.size), (field s p DeflateState.strm, ZStream.size),
     (Window.window s p, Window.windowSize s p), (Window.prevBase s p, Window.wSize s p),
     (Window.headBase s p, Window.hashSize s p),
     (Output.pendingBuf s p, Output.pendingBufSize s p)]
  nonNull : 0 < Window.window s p ∧ 0 < Output.pendingBuf s p
  level : 0 ≤ field s p DeflateState.level ∧ field s p DeflateState.level ≤ 9
  strategy : 0 ≤ field s p DeflateState.strategy ∧
    field s p DeflateState.strategy ≤ Z_FIXED

/-- The dictionary is empty and the match state at the start of a stream:
`window_size = 2 * w_size`, every head entry empty, the level's parameters
from `configTable`, and position, lookahead, insertion count, block start,
match lengths (`MIN_MATCH - 1`), pending-match flag and rolling hash at their
initial values. The window and `prev` contents are left as they are. -/
structure MatchReset (s : Globals) (p : Int) : Prop where
  windowSize : Window.windowSize s p = 2 * Window.wSize s p
  headEmpty : ∀ hash : Nat, hash < (Window.hashSize s p).toNat → Window.headEntry s p hash = 0
  config : ∃ good lazy nice chain,
    configTable[(field s p DeflateState.level).toNat]? = some (good, lazy, nice, chain) ∧
      Window.goodMatch s p = good ∧ Window.maxLazy s p = lazy ∧
      Window.niceMatch s p = nice ∧ Window.maxChain s p = chain
  strstart : Window.strstart s p = 0
  blockStart : Window.blockStart s p = 0
  lookahead : Window.lookahead s p = 0
  insert : Window.insert s p = 0
  matchLength : Window.matchLength_ s p = 2
  prevLength : Window.prevLength s p = 2
  matchAvailable : field s p DeflateState.matchAvailable = 0
  insH : Window.insH s p = 0

/-- The fields `lm_init` sets, and the head table. -/
def MatchResetCells (s : Globals) (p : Int) (index : Nat) : Prop :=
  At (p + DeflateState.windowSize) index ∨ At (p + DeflateState.goodMatch) index ∨
    At (p + DeflateState.maxLazyMatch) index ∨ At (p + DeflateState.niceMatch) index ∨
    At (p + DeflateState.maxChainLength) index ∨ At (p + DeflateState.strstart) index ∨
    At (p + DeflateState.blockStart) index ∨ At (p + DeflateState.lookahead) index ∨
    At (p + DeflateState.insert) index ∨ At (p + DeflateState.matchLength) index ∨
    At (p + DeflateState.prevLength) index ∨ At (p + DeflateState.matchAvailable) index ∨
    At (p + DeflateState.insH) index ∨ Span (Window.headBase s p) (Window.hashSize s p) index

/-- The bit buffer is empty and the tree descriptors point at the three
dynamic trees (`_tr_init`). -/
structure TreesReset (s : Globals) (p : Int) : Prop where
  aligned : Output.Aligned s p
  lDesc : field s p DeflateState.lDesc = p + DeflateState.dynLtree
  dDesc : field s p DeflateState.dDesc = p + DeflateState.dynDtree
  blDesc : field s p DeflateState.blDesc = p + DeflateState.blTree
  block : Huffman.FreshBlock s p

/-- A deflate stream at the start of a new stream, its allocation and
parameters kept (`deflateResetKeep`): no input read and no output written, no
message, data type unknown, nothing pending, header not yet written (zlib
wrapper requested iff it was), the empty-input Adler-32 checksum, no flush
yet, and the trees reset. -/
structure DeflateReset (before after : Globals) (strm : Int) : Prop where
  totalIn : ZS.totalIn after strm = 0
  totalOut : ZS.totalOut after strm = 0
  msg : field after strm ZStream.msg = 0
  dataType : field after strm ZStream.dataType = Z_UNKNOWN
  pending : Output.pendingCount after (ZS.statePtr after strm) = 0
  pendingOut : Output.pendingOut after (ZS.statePtr after strm) =
    Output.pendingBuf after (ZS.statePtr after strm)
  wrap : field after (ZS.statePtr after strm) DeflateState.wrap =
    ((field before (ZS.statePtr before strm) DeflateState.wrap).natAbs : Int)
  status : field after (ZS.statePtr after strm) DeflateState.status = DeflateState.INIT_STATE
  adler : ZS.adler after strm = Int.ofNat (ZlibFormat.adler32 [])
  lastFlush : field after (ZS.statePtr after strm) DeflateState.lastFlush = -2
  trees : TreesReset after (ZS.statePtr after strm)

/-- What `deflateInit2` and `inflateInit2` need: the memory and arena set up
(`ArenaReady`: `mem_cap` is the memory size, the read-only tables in place,
the arena mark above them), the version string readable, and the z_stream, if
any, valid and below the arena mark (so fresh allocations miss it). -/
def InitReady (state : Globals) (strm version : Int) : Prop :=
  GenBitlen.ArenaReady state ∧
    (version = 0 ∨ RegionValid state version 1) ∧
    (strm ≠ 0 → RegionValid state strm ZStream.size ∧
      StaticMemory.firstFree ≤ strm ∧ strm + ZStream.size ≤ arenaMark state)

/-- `deflateInit2`'s parameters once checked and normalized (`zlib.h`): level
0 to 9 (`Z_DEFAULT_COMPRESSION` is 6), method `Z_DEFLATED`, window bits 8 to
15 for a zlib stream or -8 to -15 for raw deflate (8 becomes 9), memory level
1 to 9, strategy 0 to `Z_FIXED`. The result is `(level, wrap, wBits,
memLevel, strategy)`, or none for parameters `deflateInit2` refuses. -/
def deflateParams (level method windowBits memLevel strategy : Int) :
    Option (Int × Int × Int × Int × Int) :=
  let level := if level = Z_DEFAULT_COMPRESSION then 6 else level
  let wrap : Int := if windowBits < 0 then 0 else 1
  let bits := if windowBits < 0 then -windowBits else windowBits
  if windowBits < -15 ∨ memLevel < 1 ∨ 9 < memLevel ∨ method ≠ Z_DEFLATED ∨
      bits < 8 ∨ 15 < bits ∨ level < 0 ∨ 9 < level ∨ strategy < 0 ∨
      Z_FIXED < strategy ∨ (bits = 8 ∧ wrap ≠ 1) then none
  else some (level, wrap, if bits = 8 then 9 else bits, memLevel, strategy)

/-- The cells a deflate allocation of `memLevel` and `wBits` takes from the
arena: the state, the window, `prev`, `head` and `pending_buf`. -/
def deflateFootprint (wBits memLevel : Int) : Int :=
  DeflateState.size + 2 * 2 ^ wBits.toNat + 2 ^ wBits.toNat + 2 ^ (memLevel + 7).toNat +
    4 * 2 ^ (memLevel + 6).toNat

def VersionOk (s : Globals) (version streamSize : Int) : Prop :=
  version ≠ 0 ∧ cell s version = cell s StaticMemory.versionAddr ∧ streamSize = ZStream.size

/-- The z_stream fields `deflateInit2` and `inflateInit2` set before
allocating: the message and the allocator pair. -/
def InitStreamCells (strm : Int) (index : Nat) : Prop :=
  At (strm + ZStream.msg) index ∨ At (strm + ZStream.zalloc) index ∨
    At (strm + ZStream.zfree) index ∨ At (strm + ZStream.opaqueField) index ∨
    At (strm + ZStream.state) index

/-- The z_stream cells `inflateInit2` may change once the stream is not null:
`InitStreamCells`, and the counters and checksum its final reset clears
(`inflateResetKeep`). -/
def InflateInitCells (strm : Int) (index : Nat) : Prop :=
  InitStreamCells strm index ∨ At (strm + ZStream.totalIn) index ∨
    At (strm + ZStream.totalOut) index ∨ At (strm + ZStream.adler) index

/-- The z_stream cells `deflateInit2` may change once its parameters are
accepted: `InitStreamCells`, and the counters, data type and checksum its
final reset clears (`deflateResetKeep`). -/
def DeflateInitCells (strm : Int) (index : Nat) : Prop :=
  InitStreamCells strm index ∨ At (strm + ZStream.totalIn) index ∨
    At (strm + ZStream.totalOut) index ∨ At (strm + ZStream.dataType) index ∨
    At (strm + ZStream.adler) index

/-- A deflate stream as `deflateInit2` leaves it on success: laid out with the
parameters' sizes (`hash_bits = memLevel + 7`, `lit_bufsize = 2^(memLevel + 6)`),
the parameters recorded, the allocator pair set, reset (`DeflateReset`) and
its dictionary empty (`MatchReset`), with no high-water mark yet. -/
structure DeflateInitialized (before after : Globals) (strm : Int)
    (params : Int × Int × Int × Int × Int) : Prop where
  layout : DeflateLayout after (ZS.statePtr after strm)
  allocators : field after strm ZStream.zalloc ≠ 0 ∧ field after strm ZStream.zfree ≠ 0
  level : field after (ZS.statePtr after strm) DeflateState.level = params.1
  wrapBits : field after (ZS.statePtr after strm) DeflateState.wBits = params.2.2.1
  hashBits : field after (ZS.statePtr after strm) DeflateState.hashBits = params.2.2.2.1 + 7
  strategy : field after (ZS.statePtr after strm) DeflateState.strategy = params.2.2.2.2
  method : field after (ZS.statePtr after strm) DeflateState.method = Z_DEFLATED
  gzhead : field after (ZS.statePtr after strm) DeflateState.gzhead = 0
  highWater : Window.highWater after (ZS.statePtr after strm) = 0
  reset : DeflateReset after after strm
  wrap : field after (ZS.statePtr after strm) DeflateState.wrap = params.2.1
  matchReset : MatchReset after (ZS.statePtr after strm)

/-- `deflateInit2(strm, level, method, windowBits, memLevel, strategy,
version, stream_size)`'s outcome: `Z_VERSION_ERROR` (nothing changed) for a
foreign version or z_stream size; `Z_STREAM_ERROR` for a null stream or
parameters `deflateParams` refuses; `Z_MEM_ERROR` when the arena cannot hold
the allocation; else `Z_OK` and an initialized stream in fresh arena cells.
On every path only the z_stream and freshly allocated cells change: the cells
set before allocating when the parameters are refused, `DeflateInitCells`
otherwise. -/
def DeflateInitOutcome (before after : Globals)
    (strm level method windowBits memLevel strategy version streamSize result : Int) : Prop :=
  (¬ VersionOk before version streamSize → result = Z_VERSION_ERROR ∧ after = before) ∧
  (VersionOk before version streamSize → strm = 0 → result = Z_STREAM_ERROR ∧ after = before) ∧
  (VersionOk before version streamSize → strm ≠ 0 →
    deflateParams level method windowBits memLevel strategy = none →
      result = Z_STREAM_ERROR ∧ MemOnly before after (InitStreamCells strm)) ∧
  (∀ params, VersionOk before version streamSize → strm ≠ 0 →
    deflateParams level method windowBits memLevel strategy = some params →
      ArenaOnly before after (fun index => DeflateInitCells strm index ∨
          Span (arenaMark before) (arenaMark after - arenaMark before) index) ∧
        (before.vars "mem_cap" <
            arenaMark before + deflateFootprint params.2.2.1 params.2.2.2.1 →
          result = Z_MEM_ERROR) ∧
        (arenaMark before + deflateFootprint params.2.2.1 params.2.2.2.1 ≤
            before.vars "mem_cap" →
          result = Z_OK ∧
            arenaMark after = arenaMark before + deflateFootprint params.2.2.1 params.2.2.2.1 ∧
            arenaMark before ≤ ZS.statePtr after strm ∧
            DeflateInitialized before after strm params))

/-! ## The inflate state -/

/-- An inflate stream at the start of a new stream (`inflateResetKeep`): no
input read, no output written, no message, the checksum reset to what the
wrapper starts from, mode `HEAD` (expecting a header), not at the last block,
no dictionary, no header flags yet, the 32 KiB distance limit, no gzip
header, an empty bit accumulator, the code tables at the start of the code
space, the sanity flag set, no back reference. The window is kept. -/
structure InflateReset (before after : Globals) (strm : Int) : Prop where
  totalIn : ZS.totalIn after strm = 0
  totalOut : ZS.totalOut after strm = 0
  total : field after (ZS.statePtr after strm) InflateState.total = 0
  msg : field after strm ZStream.msg = 0
  adler : field after (ZS.statePtr after strm) InflateState.wrap ≠ 0 →
    ZS.adler after strm = field after (ZS.statePtr after strm) InflateState.wrap % 2
  adlerKept : field after (ZS.statePtr after strm) InflateState.wrap = 0 →
    ZS.adler after strm = ZS.adler before strm
  mode : field after (ZS.statePtr after strm) InflateState.mode = InflateState.HEAD
  last : field after (ZS.statePtr after strm) InflateState.last = 0
  havedict : field after (ZS.statePtr after strm) InflateState.havedict = 0
  flags : field after (ZS.statePtr after strm) InflateState.flags = -1
  dmax : field after (ZS.statePtr after strm) InflateState.dmax = 32768
  head : field after (ZS.statePtr after strm) InflateState.head = 0
  hold : field after (ZS.statePtr after strm) InflateState.hold = 0
  bits : field after (ZS.statePtr after strm) InflateState.bits = 0
  lencode : field after (ZS.statePtr after strm) InflateState.lencode =
    ZS.statePtr after strm + InflateState.codesBase
  distcode : field after (ZS.statePtr after strm) InflateState.distcode =
    ZS.statePtr after strm + InflateState.codesBase
  next : field after (ZS.statePtr after strm) InflateState.next =
    ZS.statePtr after strm + InflateState.codesBase
  sane : field after (ZS.statePtr after strm) InflateState.sane = 1
  back : field after (ZS.statePtr after strm) InflateState.back = -1

/-- The window is empty: no bytes of history yet. -/
def InflateWindowEmpty (s : Globals) (p : Int) : Prop :=
  field s p InflateState.wsize = 0 ∧ field s p InflateState.whave = 0 ∧
    field s p InflateState.wnext = 0

/-- `inflateReset2`'s window-bits parameter (`zlib.h`): 8 to 15 for a zlib
stream (0: from the header), plus 16 for gzip or 32 for automatic detection
(both decoded here as wrapper flags), negative for raw inflate. The result is
`(wrap, wbits)`, or none for a refused value. -/
def inflateWindowParams (windowBits : Int) : Option (Int × Int) :=
  if windowBits < 0 then
    if windowBits < -15 then none
    else if -windowBits < 8 then none
    else some (0, -windowBits)
  else
    let wrap := windowBits / 16 + 5
    let bits := if windowBits < 48 then windowBits % 16 else windowBits
    if bits ≠ 0 ∧ (bits < 8 ∨ 15 < bits) then none else some (wrap, bits)

/-- An inflate stream as `inflateInit2` leaves it on success: the state block
allocated, attached, with the parameters' wrapper and window bits, no window
yet, an empty window and reset. -/
structure InflateInitialized (before after : Globals) (strm : Int) (params : Int × Int) :
    Prop where
  block : RegionValid after (ZS.statePtr after strm) InflateState.size
  attached : InflateLive after strm
  wrap : field after (ZS.statePtr after strm) InflateState.wrap = params.1
  wbits : field after (ZS.statePtr after strm) InflateState.wbits = params.2
  window : field after (ZS.statePtr after strm) InflateState.window = 0
  windowEmpty : InflateWindowEmpty after (ZS.statePtr after strm)
  reset : InflateReset before after strm

/-- `inflateInit2(strm, windowBits, version, stream_size)`'s outcome:
`Z_VERSION_ERROR` (nothing changed) for a foreign version or size;
`Z_STREAM_ERROR` for a null stream; `Z_MEM_ERROR` when the arena cannot hold
the state; `Z_STREAM_ERROR` with the state pointer cleared for refused window
bits; else `Z_OK` and an initialized stream. Past the null check only
`InflateInitCells` and freshly allocated cells change. -/
def InflateInitOutcome (before after : Globals) (strm windowBits version streamSize result : Int) :
    Prop :=
  let versionOk := version ≠ 0 ∧ cell before version % 256 = 49 ∧ streamSize = ZStream.size
  (¬ versionOk → result = Z_VERSION_ERROR ∧ after = before) ∧
  (versionOk → strm = 0 → result = Z_STREAM_ERROR ∧ after = before) ∧
  (versionOk → strm ≠ 0 →
    ArenaOnly before after (fun index => InflateInitCells strm index ∨
        Span (arenaMark before) (arenaMark after - arenaMark before) index) ∧
      (before.vars "mem_cap" < arenaMark before + InflateState.size → result = Z_MEM_ERROR) ∧
      (arenaMark before + InflateState.size ≤ before.vars "mem_cap" →
        arenaMark after = arenaMark before + InflateState.size ∧
          (inflateWindowParams windowBits = none →
            result = Z_STREAM_ERROR ∧ ZS.statePtr after strm = 0) ∧
          ∀ params, inflateWindowParams windowBits = some params →
            result = Z_OK ∧ ZS.statePtr after strm = arenaMark before ∧
              InflateInitialized before after strm params))

end LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Stream
