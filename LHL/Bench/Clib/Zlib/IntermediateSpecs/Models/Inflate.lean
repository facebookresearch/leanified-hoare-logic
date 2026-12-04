-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.InflateEnd
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateTable
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.UpdateWindow

/-!
# `inflate`: definitions

The definitions filed under `Inflate` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/Inflate.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Inflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
/-- `decodes encoded plain` means that `encoded` is a valid zlib stream whose
uncompressed bytes are exactly `plain`.  The independent concrete instance is
`ZlibFormat.Decodes` in `LHL.Bench.Clib.Zlib.Format`. -/
abbrev DecodeRelation := List Int → List Int → Prop

/-- The concrete round-trip uses zlib's canonical 32 KiB window header
(`CMF = 120`, hence `CINFO = 7`). -/
def Window15Encoded (encoded : List Int) : Prop :=
  encoded.getD 0 0 = 120
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Inflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Inflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def ValidStream (state : Globals) (strm : Int) : Prop :=
  strm ≠ 0 ∧ PutByte.cell state (strm + ZStream.zalloc) ≠ 0 ∧
    PutByte.cell state (strm + ZStream.zfree) ≠ 0 ∧
    let statePtr := PutByte.cell state (strm + ZStream.state)
    statePtr ≠ 0 ∧ PutByte.cell state (statePtr + InflateState.strm) = strm ∧
      InflateState.HEAD ≤ PutByte.cell state (statePtr + InflateState.mode) ∧
      PutByte.cell state (statePtr + InflateState.mode) ≤ InflateState.SYNC
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Inflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Inflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def Rejected (state : Globals) (strm : Int) : Prop :=
  InflateStateCheck.result state strm ≠ 0 ∨
    PutByte.cell state (strm + ZStream.nextOut) = 0 ∨
    (PutByte.cell state (strm + ZStream.nextIn) = 0 ∧
      PutByte.cell state (strm + ZStream.availIn) ≠ 0)

def ValidResult (result : Int) : Prop :=
  result = Constants.Z_OK ∨ result = Constants.Z_STREAM_END ∨
    result = Constants.Z_NEED_DICT ∨ result = Constants.Z_DATA_ERROR ∨
    result = Constants.Z_MEM_ERROR ∨ result = Constants.Z_BUF_ERROR ∨
    result = Constants.Z_STREAM_ERROR

def UInt32 (value : Int) : Prop := 0 ≤ value ∧ value < 4294967296

def UInt64 (value : Int) : Prop :=
  0 ≤ value ∧ value < 18446744073709551616

def inputTotal (state : Globals) (strm : Int) : Int :=
  BV.norm 64 (PutByte.cell state (strm + ZStream.totalIn))

def outputTotal (state : Globals) (strm : Int) : Int :=
  BV.norm 64 (PutByte.cell state (strm + ZStream.totalOut))

def inputBase (state : Globals) (strm : Int) : Int :=
  PutByte.cell state (strm + ZStream.nextIn) - inputTotal state strm

def outputBase (state : Globals) (strm : Int) : Int :=
  PutByte.cell state (strm + ZStream.nextOut) - outputTotal state strm

def inputExtent (state : Globals) (strm : Int) : Int :=
  inputTotal state strm + BV.norm 32 (PutByte.cell state (strm + ZStream.availIn))

def outputExtent (state : Globals) (strm : Int) : Int :=
  outputTotal state strm + BV.norm 32 (PutByte.cell state (strm + ZStream.availOut))

/-- Exact cumulative buffer layout.  Bases are reconstructed from the public
cursors and totals, so they remain stable across resumed calls. -/
structure StreamingLayout (state : Globals) (strm : Int) : Prop where
  inputTotalRawFits : UInt64 (PutByte.cell state (strm + ZStream.totalIn))
  outputTotalRawFits : UInt64 (PutByte.cell state (strm + ZStream.totalOut))
  availableInputFits : UInt32 (PutByte.cell state (strm + ZStream.availIn))
  availableOutputFits : UInt32 (PutByte.cell state (strm + ZStream.availOut))
  inputExtentFits : UInt64 (inputExtent state strm)
  outputExtentFits : UInt64 (outputExtent state strm)
  inputValid : RegionValid state (inputBase state strm) (inputExtent state strm)
  outputValid : RegionValid state (outputBase state strm)
    (outputExtent state strm)
  buffersDisjoint : Disjoint (inputBase state strm) (inputExtent state strm)
    (outputBase state strm) (outputExtent state strm)
  inputBytes : ByteString
    (region state (inputBase state strm) (inputExtent state strm))
  outputPrefixBytes : ByteString
    (region state (outputBase state strm) (outputTotal state strm))

/-- Bounds for the bit reservoir saved in `inflate_state`. -/
structure ReservoirInvariant (state : Globals) (statePtr : Int) : Prop where
  bits : UInt32 (PutByte.cell state (statePtr + InflateState.bits))
  bitsBelowWord : PutByte.cell state (statePtr + InflateState.bits) < 64
  hold : UInt64 (PutByte.cell state (statePtr + InflateState.hold))
  holdFitsBits :
    (PutByte.cell state (statePtr + InflateState.hold)).toNat <
      2 ^ (PutByte.cell state (statePtr + InflateState.bits)).toNat

/-- The window is absent before its first use or is a bounded circular
buffer. -/
def WindowInvariant (state : Globals) (statePtr : Int) : Prop :=
  let rawSize := BV.norm 32 (PutByte.cell state (statePtr + InflateState.wsize))
  let size := UpdateWindow.windowSize state statePtr
  let window := PutByte.cell state (statePtr + InflateState.window)
  0 < size ∧ size ≤ 32768 ∧
    ((window = 0 ∧ rawSize = 0) ∨
      (window ≠ 0 ∧ rawSize = size ∧ RegionValid state window size ∧
        0 ≤ PutByte.cell state (statePtr + InflateState.wnext) ∧
        PutByte.cell state (statePtr + InflateState.wnext) < size ∧
        0 ≤ PutByte.cell state (statePtr + InflateState.whave) ∧
        PutByte.cell state (statePtr + InflateState.whave) ≤ size)) ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.wsize)) ∧
    (window ≠ 0 →
      PutByte.cell state (statePtr + InflateState.whave) = size ∨
        PutByte.cell state (statePtr + InflateState.whave) =
          PutByte.cell state (statePtr + InflateState.wnext))

def windowBase (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (statePtr + InflateState.window)

def windowExtent (state : Globals) (statePtr : Int) : Int :=
  if windowBase state statePtr = 0 then 0
  else UpdateWindow.windowSize state statePtr

/-- The circular window contains exactly the suffix of the cumulative output
that a resumed LZ77 match is allowed to read.  `wnext` denotes the next write
slot, so the oldest retained byte starts `whave` cells before it modulo the
window size. -/
def WindowHistory (state : Globals) (strm statePtr : Int) : Prop :=
  let size :=
    (BV.norm 32 (PutByte.cell state (statePtr + InflateState.wsize))).toNat
  let haveCount :=
    (BV.norm 32 (PutByte.cell state (statePtr + InflateState.whave))).toNat
  let next :=
    (BV.norm 32 (PutByte.cell state (statePtr + InflateState.wnext))).toNat
  let total := (outputTotal state strm).toNat
  if windowBase state statePtr = 0 then
    haveCount = 0 ∧ total = 0
  else
    haveCount = min size total ∧
      ∀ index, index < haveCount →
        BV.norm 8
            (PutByte.cell state
              (windowBase state statePtr +
                Int.ofNat ((next + size - haveCount + index) % size))) =
          BV.norm 8
            (PutByte.cell state
              (outputBase state strm + Int.ofNat (total - haveCount + index)))

/-- A decoding table installed in the inline `codes` arena. -/
structure DecodeTableInvariant (state : Globals) (statePtr tablePtr : Int)
    (root : Nat) (lengths : List Nat) (kind capacity : Int) : Prop where
  tableLower : statePtr + InflateState.codesBase ≤ tablePtr
  tableUpper : tablePtr + capacity * InflateState.codeCells ≤
    statePtr + InflateState.back
  tableValid : RegionValid state tablePtr (capacity * InflateState.codeCells)
  rootFits : 2 ^ root ≤ capacity.toNat
  represented : InflateTable.DecodeTableRep state tablePtr root lengths kind
  rootBits : InflateTable.RootEntryBitsValid state tablePtr root
  subtableBits : InflateTable.SubtableEntryBitsValid state tablePtr root lengths
  subtableRegions :
    InflateTable.SubtableRegionsValid state tablePtr root lengths kind
  rootProgress : InflateTable.RootPrefixProgress state tablePtr root lengths
  subtableProgress :
    InflateTable.SubtablePrefixProgress state tablePtr root lengths
  linksBounded : InflateTable.SubtableLinksBounded state tablePtr root lengths

def HuffmanTablesFor (state : Globals) (statePtr : Int)
    (literalLengths distanceLengths : List Nat) : Prop :=
  ∃ literalRoot distanceRoot literalPtr distancePtr,
    PutByte.cell state (statePtr + InflateState.lencode) = literalPtr ∧
    PutByte.cell state (statePtr + InflateState.distcode) = distancePtr ∧
    PutByte.cell state (statePtr + InflateState.lenbits) = Int.ofNat literalRoot ∧
    PutByte.cell state (statePtr + InflateState.distbits) = Int.ofNat distanceRoot ∧
    DecodeTableInvariant state statePtr literalPtr literalRoot literalLengths
      LHL.Bench.Clib.Zlib.InflateTable.LENS InflateState.enoughLens ∧
    DecodeTableInvariant state statePtr distancePtr distanceRoot distanceLengths
      LHL.Bench.Clib.Zlib.InflateTable.DISTS InflateState.enoughDists

def HuffmanTablesInvariant (state : Globals) (statePtr : Int) : Prop :=
  ∃ literalLengths distanceLengths,
    HuffmanTablesFor state statePtr literalLengths distanceLengths

def mode (state : Globals) (statePtr : Int) : Int :=
  PutByte.cell state (statePtr + InflateState.mode)

def DynamicHeaderInvariant (state : Globals) (statePtr : Int) : Prop :=
  let nlen := BV.norm 32 (PutByte.cell state (statePtr + InflateState.nlen))
  let ndist := BV.norm 32 (PutByte.cell state (statePtr + InflateState.ndist))
  let ncode := BV.norm 32 (PutByte.cell state (statePtr + InflateState.ncode))
  let haveCount := BV.norm 32 (PutByte.cell state (statePtr + InflateState.haveField))
  UInt32 (PutByte.cell state (statePtr + InflateState.haveField)) ∧
    257 ≤ nlen ∧ nlen ≤ 286 ∧ 1 ≤ ndist ∧ ndist ≤ 30 ∧
    4 ≤ ncode ∧ ncode ≤ 19 ∧ haveCount ≤ nlen + ndist ∧
    nlen + ndist ≤ InflateState.lensCount ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.nlen)) ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.ndist)) ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.ncode))

def CodeLengthTableFor (state : Globals) (statePtr : Int)
    (alphabet : List Nat) : Prop :=
  let tablePtr := PutByte.cell state (statePtr + InflateState.lencode)
  let root := (PutByte.cell state (statePtr + InflateState.lenbits)).toNat
  DecodeTableInvariant state statePtr tablePtr root alphabet
    LHL.Bench.Clib.Zlib.InflateTable.CODES 128

/-- A code-length decoding table remembers the alphabet from which it was
built.  The source later reuses `lens` for decoded literal/distance lengths,
so that mutable region cannot identify the installed table after CODELENS has
started. -/
def CodeLengthTableInvariant (state : Globals) (statePtr : Int) : Prop :=
  ∃ alphabet, CodeLengthTableFor state statePtr alphabet

def StoredCopyInvariant (state : Globals) (strm statePtr : Int) : Prop :=
  UInt32 (PutByte.cell state (statePtr + InflateState.length)) ∧
    UInt32 (PutByte.cell state (strm + ZStream.availIn)) ∧
    UInt32 (PutByte.cell state (strm + ZStream.availOut))

def MatchInvariant (state : Globals) (statePtr : Int) : Prop :=
  let length := BV.norm 32 (PutByte.cell state (statePtr + InflateState.length))
  let distance := BV.norm 32 (PutByte.cell state (statePtr + InflateState.offset))
  0 < length ∧ length ≤ 258 ∧ 0 < distance ∧ distance ≤ 32768 ∧
    PutByte.cell state (statePtr + InflateState.window) ≠ 0 ∧
    distance ≤ PutByte.cell state (statePtr + InflateState.whave) ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.length)) ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.offset))

def ModeInvariant (state : Globals) (strm statePtr : Int) : Prop :=
  let current := mode state statePtr
  (current = InflateState.HEAD ∧
      0 ≤ PutByte.cell state (statePtr + InflateState.wbits) ∧
      PutByte.cell state (statePtr + InflateState.wbits) ≤ 15) ∨
  current = InflateState.FLAGS ∨ current = InflateState.TIME ∨
  current = InflateState.OS ∨ current = InflateState.EXLEN ∨
  current = InflateState.EXTRA ∨ current = InflateState.NAME ∨
  current = InflateState.COMMENT ∨ current = InflateState.HCRC ∨
  current = InflateState.DICTID ∨ current = InflateState.DICT ∨
  current = InflateState.TYPE ∨ current = InflateState.TYPEDO ∨
  current = InflateState.STORED ∨
  (current = InflateState.COPY_ ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.length))) ∨
  (current = InflateState.COPY ∧ StoredCopyInvariant state strm statePtr) ∨
  current = InflateState.TABLE ∨
  (current = InflateState.LENLENS ∧ DynamicHeaderInvariant state statePtr) ∨
  (current = InflateState.CODELENS ∧ DynamicHeaderInvariant state statePtr ∧
    CodeLengthTableInvariant state statePtr) ∨
  (current = InflateState.LEN_ ∧ HuffmanTablesInvariant state statePtr) ∨
  (current = InflateState.LEN ∧ HuffmanTablesInvariant state statePtr) ∨
  (current = InflateState.LENEXT ∧ HuffmanTablesInvariant state statePtr ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.extra)) ∧
    PutByte.cell state (statePtr + InflateState.extra) ≤ 5) ∨
  (current = InflateState.DIST ∧ HuffmanTablesInvariant state statePtr) ∨
  (current = InflateState.DISTEXT ∧ HuffmanTablesInvariant state statePtr ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.extra)) ∧
    PutByte.cell state (statePtr + InflateState.extra) ≤ 13) ∨
  (current = InflateState.MATCH ∧ HuffmanTablesInvariant state statePtr ∧
    MatchInvariant state statePtr) ∨
  (current = InflateState.LIT ∧ HuffmanTablesInvariant state statePtr ∧
    UInt32 (PutByte.cell state (statePtr + InflateState.length)) ∧
    PutByte.cell state (statePtr + InflateState.length) < 256) ∨
  current = InflateState.CHECK ∨ current = InflateState.LENGTH ∨
  current = InflateState.DONE ∨ current = InflateState.BAD ∨
  current = InflateState.MEM ∨ current = InflateState.SYNC

/-- Huffman modes that may resume after the per-symbol `back := 0` reset. -/
def HuffmanResumeMode (current : Int) : Prop :=
  current = InflateState.LENEXT ∨ current = InflateState.DIST ∨
    current = InflateState.DISTEXT

/-- A resumed Huffman token keeps the 32-bit `back` counter produced after the
per-symbol reset.  Buffer safety itself is orientation-independent and is
carried by `StaticReady`'s `PairwiseDisjoint`. -/
def HuffmanResumeBack (state : Globals) (statePtr : Int) : Prop :=
  let current := mode state statePtr
  HuffmanResumeMode current →
    UInt32 (PutByte.cell state (statePtr + InflateState.back))

def StaticReady (state : Globals) (strm : Int) : Prop :=
  RegionValid state strm ZStream.size ∧
    Inflate.ValidStream state strm ∧ ¬ Rejected state strm ∧
    ∃ statePtr,
      PutByte.cell state (strm + ZStream.state) = statePtr ∧
      RegionValid state statePtr InflateState.size ∧
      PutByte.cell state (statePtr + InflateState.strm) = strm ∧
      PutByte.cell state (statePtr + InflateState.wbits) = 15 ∧
      (0 < PutByte.cell state (statePtr + InflateState.dmax) ∧
        PutByte.cell state (statePtr + InflateState.dmax) ≤ 32768) ∧
      UpdateWindow.windowSize state statePtr = 32768 ∧
      StaticMemory.firstFree ≤ statePtr ∧
      statePtr + InflateState.size ≤ state.vars "heap_top" ∧
      StreamingLayout state strm ∧
      GenBitlen.UserRegion state (outputBase state strm) (outputExtent state strm) ∧
      ReservoirInvariant state statePtr ∧
      UInt32 (PutByte.cell state (statePtr + InflateState.last)) ∧
      WindowInvariant state statePtr ∧
      WindowHistory state strm statePtr ∧
      PairwiseDisjoint
        [(strm, ZStream.size),
         (inputBase state strm, inputExtent state strm),
         (outputBase state strm, outputExtent state strm),
         (statePtr, InflateState.size),
         (windowBase state statePtr, windowExtent state statePtr)] ∧
      (ModeInvariant state strm statePtr ∧ HuffmanResumeBack state statePtr) ∧
      GenBitlen.ArenaReady state ∧
      state.vars "heap_top" + 32 ≤ state.vars "mem_cap" ∧
      (windowBase state statePtr = 0 →
        state.vars "heap_top" + 32768 + 32 ≤ state.vars "mem_cap") ∧
      /- `inflate` publishes the register cache back through `strm`.  Keeping
      the stream in user memory prevents those stores from corrupting the
      immutable static tables represented by `ArenaReady`. -/
      GenBitlen.UserRegion state strm ZStream.size ∧
      /- `inflate_table` uses `[heap_top, heap_top + 32)` as scratch, so an
      allocated sliding window must lie below the heap frontier. -/
      (windowBase state statePtr = 0 ∨
        windowBase state statePtr + windowExtent state statePtr ≤
          state.vars "heap_top")

def lowBits : Nat → Nat → List Nat
  | _, 0 => []
  | value, count + 1 => value % 2 :: lowBits (value / 2) count

def readerRemaining (reader : ZlibFormat.Reader) : List Nat :=
  reader.bits.drop reader.pos

def savedReader (state : Globals) (strm statePtr : Int)
    (encoded : List Int) : ZlibFormat.Reader where
  bits := ZlibFormat.bitsOfBytes (encoded.map Int.toNat)
  pos := (inputTotal state strm).toNat * 8 -
    (PutByte.cell state (statePtr + InflateState.bits)).toNat

/-- The DEFLATE payload, excluding the two-byte zlib header and four-byte
Adler trailer. -/
def payloadBytes (encoded : List Int) : List Nat :=
  ((encoded.drop 2).take (encoded.length - 6)).map Int.toNat

/-- The saved bit cursor expressed relative to the start of the DEFLATE
payload.  Live block modes have already consumed the two-byte zlib header. -/
def payloadReader (state : Globals) (strm statePtr : Int)
    (encoded : List Int) : ZlibFormat.Reader where
  bits := ZlibFormat.bitsOfBytes (payloadBytes encoded)
  pos := ((inputTotal state strm).toNat * 8 -
    (PutByte.cell state (statePtr + InflateState.bits)).toNat) - 16

def ReservoirCursor (state : Globals) (strm statePtr : Int)
    (encoded : List Int) : Prop :=
  let consumedBytes := (inputTotal state strm).toNat
  let bufferedBits := (PutByte.cell state (statePtr + InflateState.bits)).toNat
  bufferedBits ≤ consumedBytes * 8 ∧
    readerRemaining (savedReader state strm statePtr encoded) =
      lowBits (PutByte.cell state (statePtr + InflateState.hold)).toNat bufferedBits ++
        ZlibFormat.bitsOfBytes (encoded.drop consumedBytes |>.map Int.toNat)

def decodedPrefix (state : Globals) (strm : Int) : List Int :=
  region state (outputBase state strm) (outputTotal state strm)

def CompletedStream (state : Globals) (strm : Int)
    (encoded decoded : List Int) : Prop :=
  inputTotal state strm = Int.ofNat encoded.length ∧
    outputTotal state strm = Int.ofNat decoded.length ∧
    region state (inputBase state strm) (inputTotal state strm) = encoded ∧
    region state (outputBase state strm) (outputTotal state strm) = decoded

def outputNat (state : Globals) (strm : Int) : List Nat :=
  (decodedPrefix state strm).map Int.toNat

def adlerTrailerNat (plain : List Int) : List Nat :=
  let checksum := ZlibFormat.adler32 (plain.map Int.toNat)
  [checksum / 16777216 % 256, checksum / 65536 % 256,
    checksum / 256 % 256, checksum % 256]

/-- A single immutable plan for the complete wrapped stream.  Every suspended
phase below resumes toward the same end-of-payload reader. -/
structure WrappedPlan (encoded decoded : List Int) where
  format : ZlibFormat.Decodes encoded decoded
  window15 : Window15Encoded encoded
  blockEnd : ZlibFormat.Reader
  blocks : ∃ fuel,
    ZlibFormat.decodeBlocks fuel
      { bits := ZlibFormat.bitsOfBytes (payloadBytes encoded), pos := 0 } [] =
        some (decoded.map Int.toNat, blockEnd)
  payloadEnd : (blockEnd.pos + 7) / 8 = (payloadBytes encoded).length
  trailerValue :
    let trailer := (encoded.drop (encoded.length - 4)).map Int.toNat
    ZlibFormat.adler32 (decoded.map Int.toNat) =
      trailer.getD 0 0 * 16777216 + trailer.getD 1 0 * 65536 +
        trailer.getD 2 0 * 256 + trailer.getD 3 0

def BlockCompletionTo (state : Globals) (statePtr : Int)
    (decoded : List Int) (output : List Nat)
    (reader endReader : ZlibFormat.Reader) : Prop :=
  (PutByte.cell state (statePtr + InflateState.last) ≠ 0 ∧
      output = decoded.map Int.toNat ∧ reader = endReader) ∨
    (PutByte.cell state (statePtr + InflateState.last) = 0 ∧
      ∃ fuel,
        ZlibFormat.decodeBlocks fuel reader output =
          some (decoded.map Int.toNat, endReader))

def CompressedContinuationTo (state : Globals) (strm statePtr : Int)
    (decoded : List Int) (literalLengths distanceLengths : List Nat)
    (reader endReader : ZlibFormat.Reader) : Prop :=
  ∃ fuel blockOutput blockReader,
    ZlibFormat.decodeCompressed literalLengths distanceLengths fuel reader
        (outputNat state strm) = some (blockOutput, blockReader) ∧
      BlockCompletionTo state statePtr decoded blockOutput blockReader endReader

/-- Complete the current length/distance pair, then resume at the next
literal/length symbol.  This is the common suffix for the three modes that
suspend in the middle of a compressed token. -/
def AfterMatchContinuationTo (state : Globals) (strm statePtr : Int)
    (decoded : List Int) (literalLengths distanceLengths : List Nat)
    (length distance : Nat) (reader endReader : ZlibFormat.Reader) : Prop :=
  ∃ copied fuel blockOutput blockReader,
    ZlibFormat.copyDistance length distance (outputNat state strm) =
        some copied ∧
      ZlibFormat.decodeCompressed literalLengths distanceLengths fuel reader
          copied = some (blockOutput, blockReader) ∧
      BlockCompletionTo state statePtr decoded blockOutput blockReader endReader

/-- In `LENEXT` the literal/length symbol has already been consumed.  The
saved reader therefore starts at its extra length bits, not at a fresh
literal/length symbol. -/
def LengthExtraContinuationTo (state : Globals) (strm statePtr : Int)
    (encoded decoded : List Int) (literalLengths distanceLengths : List Nat)
    (endReader : ZlibFormat.Reader) : Prop :=
  ∃ lengthIndex lengthOffset afterLength distanceSymbol afterSymbol
      distanceOffset afterDistance,
    lengthIndex < ZlibFormat.lengthBase.length ∧
      PutByte.cell state (statePtr + InflateState.length) =
        Int.ofNat (ZlibFormat.lengthBase.getD lengthIndex 0) ∧
      PutByte.cell state (statePtr + InflateState.extra) =
        Int.ofNat (ZlibFormat.lengthExtra.getD lengthIndex 0) ∧
      (payloadReader state strm statePtr encoded).readBits
          (ZlibFormat.lengthExtra.getD lengthIndex 0) =
        some (lengthOffset, afterLength) ∧
      ZlibFormat.decodeSymbol distanceLengths afterLength =
        some (distanceSymbol, afterSymbol) ∧
      distanceSymbol < 30 ∧
      afterSymbol.readBits
          (ZlibFormat.distanceExtra.getD distanceSymbol 0) =
        some (distanceOffset, afterDistance) ∧
      AfterMatchContinuationTo state strm statePtr decoded literalLengths
        distanceLengths
        (ZlibFormat.lengthBase.getD lengthIndex 0 + lengthOffset)
        (ZlibFormat.distanceBase.getD distanceSymbol 0 + distanceOffset)
        afterDistance endReader

/-- In `DIST` the complete match length is already fixed and the saved reader
starts at the distance symbol. -/
def DistanceContinuationTo (state : Globals) (strm statePtr : Int)
    (encoded decoded : List Int) (literalLengths distanceLengths : List Nat)
    (endReader : ZlibFormat.Reader) : Prop :=
  ∃ length distanceSymbol afterSymbol distanceOffset afterDistance,
    PutByte.cell state (statePtr + InflateState.length) = Int.ofNat length ∧
      3 ≤ length ∧ length ≤ 258 ∧
      ZlibFormat.decodeSymbol distanceLengths
          (payloadReader state strm statePtr encoded) =
        some (distanceSymbol, afterSymbol) ∧
      distanceSymbol < 30 ∧
      afterSymbol.readBits
          (ZlibFormat.distanceExtra.getD distanceSymbol 0) =
        some (distanceOffset, afterDistance) ∧
      AfterMatchContinuationTo state strm statePtr decoded literalLengths
        distanceLengths length
        (ZlibFormat.distanceBase.getD distanceSymbol 0 + distanceOffset)
        afterDistance endReader

/-- In `DISTEXT` the distance symbol has already been consumed.  Its base and
extra-bit count are retained in the C state and the saved reader starts at the
extra distance bits. -/
def DistanceExtraContinuationTo (state : Globals) (strm statePtr : Int)
    (encoded decoded : List Int) (literalLengths distanceLengths : List Nat)
    (endReader : ZlibFormat.Reader) : Prop :=
  ∃ length distanceSymbol distanceOffset afterDistance,
    PutByte.cell state (statePtr + InflateState.length) = Int.ofNat length ∧
      3 ≤ length ∧ length ≤ 258 ∧
      distanceSymbol < 30 ∧
      PutByte.cell state (statePtr + InflateState.offset) =
        Int.ofNat (ZlibFormat.distanceBase.getD distanceSymbol 0) ∧
      PutByte.cell state (statePtr + InflateState.extra) =
        Int.ofNat (ZlibFormat.distanceExtra.getD distanceSymbol 0) ∧
      (payloadReader state strm statePtr encoded).readBits
          (ZlibFormat.distanceExtra.getD distanceSymbol 0) =
        some (distanceOffset, afterDistance) ∧
      AfterMatchContinuationTo state strm statePtr decoded literalLengths
        distanceLengths length
        (ZlibFormat.distanceBase.getD distanceSymbol 0 + distanceOffset)
        afterDistance endReader

def partialAlphabet (state : Globals) (statePtr : Int)
    (haveCount : Nat) : List Nat :=
  (List.range haveCount).foldl (fun alphabet index =>
      let symbol := ZlibFormat.codeLengthOrder.getD index 0
      ZlibFormat.setAtD alphabet symbol
        (BV.norm 16
          (PutByte.cell state
            (statePtr + InflateState.lensBase + Int.ofNat symbol))).toNat)
    (List.replicate 19 0)

def currentLengths (state : Globals) (statePtr : Int)
    (haveCount : Nat) : List Nat :=
  (region state (statePtr + InflateState.lensBase)
    (Int.ofNat haveCount)).map (fun value => (BV.norm 16 value).toNat)

def DynamicResult (state : Globals) (strm statePtr : Int)
    (decoded : List Int) (literalCount distanceCount : Nat)
    (lengths : List Nat) (afterTrees endReader : ZlibFormat.Reader) : Prop :=
  lengths.length = literalCount + distanceCount ∧
    lengths.getD 256 0 ≠ 0 ∧
    ZlibFormat.validCodeLengths (lengths.take literalCount) true = true ∧
    ZlibFormat.validCodeLengths
      ((lengths.drop literalCount).take distanceCount) true = true ∧
    CompressedContinuationTo state strm statePtr decoded
      (lengths.take literalCount)
      ((lengths.drop literalCount).take distanceCount)
      afterTrees endReader

def AlphabetTail (state : Globals) (strm statePtr : Int)
    (encoded decoded : List Int) (literalCount distanceCount codeCount
      haveCount : Nat) (endReader : ZlibFormat.Reader) : Prop :=
  ∃ alphabet afterAlphabet,
    ZlibFormat.readCodeLengthAlphabet (codeCount - haveCount) haveCount
        (payloadReader state strm statePtr encoded)
        (partialAlphabet state statePtr haveCount) =
      some (alphabet, afterAlphabet) ∧
    (∀ width ∈ partialAlphabet state statePtr haveCount, width ≤ 7) ∧
    (∀ index < haveCount,
      0 ≤ PutByte.cell state (statePtr + InflateState.lensBase +
        Int.ofNat (ZlibFormat.codeLengthOrder.getD index 0)) ∧
      PutByte.cell state (statePtr + InflateState.lensBase +
        Int.ofNat (ZlibFormat.codeLengthOrder.getD index 0)) ≤ 7) ∧
    ZlibFormat.validCodeLengths alphabet false = true ∧
    ∃ fuel lengths afterTrees,
      ZlibFormat.readEncodedLengths alphabet
          (literalCount + distanceCount) fuel afterAlphabet [] =
        some (lengths, afterTrees) ∧
      DynamicResult state strm statePtr decoded literalCount distanceCount
        lengths afterTrees endReader

def LengthsTail (state : Globals) (strm statePtr : Int)
    (encoded decoded : List Int) (literalCount distanceCount haveCount : Nat)
    (alphabet : List Nat) (endReader : ZlibFormat.Reader) : Prop :=
  (∀ index < haveCount,
      0 ≤ PutByte.cell state
          (statePtr + InflateState.lensBase + Int.ofNat index) ∧
        PutByte.cell state
          (statePtr + InflateState.lensBase + Int.ofNat index) ≤ 15) ∧
    ∃ fuel lengths afterTrees,
      ZlibFormat.readEncodedLengths alphabet (literalCount + distanceCount) fuel
          (payloadReader state strm statePtr encoded)
          (currentLengths state statePtr haveCount) =
        some (lengths, afterTrees) ∧
      DynamicResult state strm statePtr decoded literalCount distanceCount
        lengths afterTrees endReader

def StoredCopyContinuation (state : Globals) (strm statePtr : Int)
    (encoded decoded : List Int) (endReader : ZlibFormat.Reader) : Prop :=
  PutByte.cell state (statePtr + InflateState.bits) = 0 ∧
    PutByte.cell state (statePtr + InflateState.hold) = 0 ∧
    ∃ remaining blockReader,
      PutByte.cell state (statePtr + InflateState.length) =
          Int.ofNat remaining.length ∧
      ZlibFormat.Reader.readBytes remaining.length
          (payloadReader state strm statePtr encoded) =
        some (remaining, blockReader) ∧
      BlockCompletionTo state statePtr decoded
        (outputNat state strm ++ remaining) blockReader endReader ∧
      2 ≤ inputTotal state strm

/-- The running Adler state is exactly the checksum of the bytes already
produced.  Every later successful phase
must preserve it across suspensions. -/
def RunningChecksum (state : Globals) (strm statePtr : Int) : Prop :=
  BV.norm 32 (PutByte.cell state (statePtr + InflateState.check)) =
    Int.ofNat (ZlibFormat.adler32 (outputNat state strm))

/-- Header parsing initializes the running checksum, while terminal error
modes no longer participate in successful semantic continuation. -/
def ChecksumCoherent (state : Globals) (strm statePtr : Int) : Prop :=
  let current := mode state statePtr
  current = InflateState.HEAD ∨
    current = InflateState.BAD ∨ current = InflateState.MEM ∨
    current = InflateState.SYNC ∨ RunningChecksum state strm statePtr

/-- In every live compressed-data phase, the saved reservoir cursor has
already passed the two-byte wrapper header.  -/
def PayloadCursorAligned (state : Globals) (strm statePtr : Int) : Prop :=
  16 + (PutByte.cell state (statePtr + InflateState.bits)).toNat ≤
    (inputTotal state strm).toNat * 8

/-- The accumulated Huffman-code width and the pending length-extra width fit
in the 32-bit `back` field.  -/
def LengthExtraBackEnvelope (state : Globals) (statePtr : Int) : Prop :=
  PutByte.cell state (statePtr + InflateState.back) +
      PutByte.cell state (statePtr + InflateState.extra) < 4294967296

/-- Exact independent-decoder state corresponding to every live C mode. -/
def SemanticCoherence (state : Globals) (strm statePtr : Int)
    (encoded decoded : List Int) (plan : WrappedPlan encoded decoded) : Prop :=
  let current := mode state statePtr
  BV.binaryTotal 32 .and
      (PutByte.cell state (statePtr + InflateState.wrap)) 4 ≠ 0 ∧
  ChecksumCoherent state strm statePtr ∧
  ((current = InflateState.HEAD ∧
      -- Before validation, `needBits 16` may suspend after the first byte.
      -- `ReservoirCursor` supplies its value; only the byte/bit progress must
      -- be recorded here to make that suspended state resumable.
      (inputTotal state strm = 0 ∨
        (inputTotal state strm = 1 ∧
          PutByte.cell state (statePtr + InflateState.bits) = 8)) ∧
      outputTotal state strm = 0 ∧
      PutByte.cell state (statePtr + InflateState.last) = 0) ∨
  ((current = InflateState.TYPE ∨ current = InflateState.TYPEDO) ∧
    -- `inputTotal = 1, bits = 3` makes the saved cursor read the wrapper,
    -- while even `inputTotal = 2, bits = 3` leaves it three bits before the
    -- payload.  This exact bound aligns the cached and payload-relative cursors.
    16 + (PutByte.cell state (statePtr + InflateState.bits)).toNat ≤
      (inputTotal state strm).toNat * 8 ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    BlockCompletionTo state statePtr decoded (outputNat state strm)
      (payloadReader state strm statePtr encoded) plan.blockEnd) ∨
  (current = InflateState.STORED ∧
    16 + (PutByte.cell state (statePtr + InflateState.bits)).toNat ≤
      (inputTotal state strm).toNat * 8 ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 32 ∧
    ∃ blockOutput blockReader,
      ZlibFormat.decodeStored (payloadReader state strm statePtr encoded)
          (outputNat state strm) = some (blockOutput, blockReader) ∧
        BlockCompletionTo state statePtr decoded blockOutput blockReader
          plan.blockEnd) ∨
  ((current = InflateState.COPY_ ∨ current = InflateState.COPY) ∧
    StoredCopyContinuation state strm statePtr encoded decoded plan.blockEnd) ∨
  (current = InflateState.TABLE ∧
    16 + (PutByte.cell state (statePtr + InflateState.bits)).toNat ≤
      (inputTotal state strm).toNat * 8 ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    ∃ literalLengths distanceLengths afterTrees,
      ZlibFormat.readDynamicTrees (payloadReader state strm statePtr encoded) =
          some (literalLengths, distanceLengths, afterTrees) ∧
        DynamicResult state strm statePtr decoded literalLengths.length
          distanceLengths.length (literalLengths ++ distanceLengths)
          afterTrees plan.blockEnd) ∨
  (current = InflateState.LENLENS ∧
    16 + (PutByte.cell state (statePtr + InflateState.bits)).toNat ≤
      (inputTotal state strm).toNat * 8 ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    (BV.norm 32
      (PutByte.cell state (statePtr + InflateState.haveField))).toNat ≤
      (BV.norm 32 (PutByte.cell state (statePtr + InflateState.ncode))).toNat ∧
    AlphabetTail state strm statePtr encoded decoded
      (BV.norm 32 (PutByte.cell state (statePtr + InflateState.nlen))).toNat
      (BV.norm 32 (PutByte.cell state (statePtr + InflateState.ndist))).toNat
      (BV.norm 32 (PutByte.cell state (statePtr + InflateState.ncode))).toNat
      (BV.norm 32
        (PutByte.cell state (statePtr + InflateState.haveField))).toNat
      plan.blockEnd) ∨
  (current = InflateState.CODELENS ∧
    16 + (PutByte.cell state (statePtr + InflateState.bits)).toNat ≤
      (inputTotal state strm).toNat * 8 ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    ∃ alphabet,
      CodeLengthTableFor state statePtr alphabet ∧
      alphabet.length = 19 ∧
      (∀ width ∈ alphabet,
        width ≤ (PutByte.cell state (statePtr + InflateState.lenbits)).toNat) ∧
      ZlibFormat.validCodeLengths alphabet false = true ∧
      LengthsTail state strm statePtr encoded decoded
        (BV.norm 32 (PutByte.cell state (statePtr + InflateState.nlen))).toNat
        (BV.norm 32 (PutByte.cell state (statePtr + InflateState.ndist))).toNat
        (BV.norm 32
          (PutByte.cell state (statePtr + InflateState.haveField))).toNat
        alphabet plan.blockEnd) ∨
  ((current = InflateState.LEN_ ∨ current = InflateState.LEN) ∧
    PayloadCursorAligned state strm statePtr ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    ∃ literalLengths distanceLengths,
      HuffmanTablesFor state statePtr literalLengths distanceLengths ∧
        CompressedContinuationTo state strm statePtr decoded literalLengths
          distanceLengths (payloadReader state strm statePtr encoded)
          plan.blockEnd) ∨
  (current = InflateState.LENEXT ∧
    PayloadCursorAligned state strm statePtr ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    LengthExtraBackEnvelope state statePtr ∧
    ∃ literalLengths distanceLengths,
      HuffmanTablesFor state statePtr literalLengths distanceLengths ∧
        LengthExtraContinuationTo state strm statePtr encoded decoded
          literalLengths distanceLengths plan.blockEnd) ∨
  (current = InflateState.DIST ∧
    PayloadCursorAligned state strm statePtr ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    ∃ literalLengths distanceLengths,
      HuffmanTablesFor state statePtr literalLengths distanceLengths ∧
        DistanceContinuationTo state strm statePtr encoded decoded
          literalLengths distanceLengths plan.blockEnd) ∨
  (current = InflateState.DISTEXT ∧
    PayloadCursorAligned state strm statePtr ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    ∃ literalLengths distanceLengths,
      HuffmanTablesFor state statePtr literalLengths distanceLengths ∧
        DistanceExtraContinuationTo state strm statePtr encoded decoded
          literalLengths distanceLengths plan.blockEnd) ∨
  (current = InflateState.LIT ∧
    PayloadCursorAligned state strm statePtr ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    ∃ literalLengths distanceLengths fuel literal suffix,
      HuffmanTablesFor state statePtr literalLengths distanceLengths ∧
      PutByte.cell state (statePtr + InflateState.length) = literal ∧
      0 ≤ literal ∧ literal < 256 ∧
      decoded = decodedPrefix state strm ++ literal :: suffix ∧
      ∃ blockOutput blockReader,
        ZlibFormat.decodeCompressed literalLengths distanceLengths fuel
            (payloadReader state strm statePtr encoded)
            ((decodedPrefix state strm ++ [literal]).map Int.toNat) =
          some (blockOutput, blockReader) ∧
        BlockCompletionTo state statePtr decoded blockOutput blockReader
          plan.blockEnd) ∨
  (current = InflateState.MATCH ∧
    PayloadCursorAligned state strm statePtr ∧
    (PutByte.cell state (statePtr + InflateState.bits)).toNat < 35 ∧
    ∃ literalLengths distanceLengths fuel length distance suffix extended,
      HuffmanTablesFor state statePtr literalLengths distanceLengths ∧
      PutByte.cell state (statePtr + InflateState.length) = Int.ofNat length ∧
      PutByte.cell state (statePtr + InflateState.offset) = Int.ofNat distance ∧
      ZlibFormat.copyDistance length distance
          (outputNat state strm) = some extended ∧
      decoded = extended.map Int.ofNat ++ suffix ∧
      ∃ blockOutput blockReader,
        ZlibFormat.decodeCompressed literalLengths distanceLengths fuel
            (payloadReader state strm statePtr encoded) extended =
          some (blockOutput, blockReader) ∧
        BlockCompletionTo state statePtr decoded blockOutput blockReader
          plan.blockEnd) ∨
  (current = InflateState.CHECK ∧ outputNat state strm = decoded.map Int.toNat ∧
    readerRemaining (savedReader state strm statePtr encoded) =
      ZlibFormat.bitsOfBytes (adlerTrailerNat decoded) ∧
    BV.norm 32 (PutByte.cell state (statePtr + InflateState.check)) =
      Int.ofNat (ZlibFormat.adler32 (decoded.map Int.toNat))) ∨
  (current = InflateState.DONE ∧
    CompletedStream state strm encoded decoded) ∨
  current = InflateState.BAD ∨ current = InflateState.MEM ∨
    current = InflateState.SYNC)

/-- A complete encoded stream and its expected decoded output, together with
the cumulative prefixes and exact RFC phase carried between `inflate` calls. -/
def SemanticContinuation (decodes : DecodeRelation)
    (state : Globals) (strm : Int) : Prop :=
  ∃ statePtr encoded decoded inputSuffix outputSuffix,
    PutByte.cell state (strm + ZStream.state) = statePtr ∧
    decodes encoded decoded ∧
    region state (inputBase state strm) (Int.ofNat encoded.length) = encoded ∧
    region state (outputBase state strm) (outputTotal state strm) ++
        outputSuffix = decoded ∧
    region state (inputBase state strm) (inputTotal state strm) ++
        inputSuffix = encoded ∧
    ReservoirCursor state strm statePtr encoded ∧
    inputExtent state strm ≤ Int.ofNat encoded.length ∧
    GenBitlen.UserRegion state (inputBase state strm) (Int.ofNat encoded.length) ∧
    PairwiseDisjoint
      [(strm, ZStream.size),
       (inputBase state strm, Int.ofNat encoded.length),
       (outputBase state strm, outputExtent state strm),
       (statePtr, InflateState.size),
       (windowBase state statePtr, windowExtent state statePtr)] ∧
    ∃ plan : WrappedPlan encoded decoded,
      SemanticCoherence state strm statePtr encoded decoded plan

/-- The same continuation with its encoded and decoded streams fixed by the
caller.  -/
def SemanticContinuationFor (decodes : DecodeRelation)
    (state : Globals) (strm : Int) (encoded decoded : List Int) : Prop :=
  ∃ statePtr inputSuffix outputSuffix,
    PutByte.cell state (strm + ZStream.state) = statePtr ∧
    decodes encoded decoded ∧
    region state (inputBase state strm) (Int.ofNat encoded.length) = encoded ∧
    region state (outputBase state strm) (outputTotal state strm) ++
        outputSuffix = decoded ∧
    region state (inputBase state strm) (inputTotal state strm) ++
        inputSuffix = encoded ∧
    ReservoirCursor state strm statePtr encoded ∧
    inputExtent state strm ≤ Int.ofNat encoded.length ∧
    GenBitlen.UserRegion state (inputBase state strm) (Int.ofNat encoded.length) ∧
    PairwiseDisjoint
      [(strm, ZStream.size),
       (inputBase state strm, Int.ofNat encoded.length),
       (outputBase state strm, outputExtent state strm),
       (statePtr, InflateState.size),
       (windowBase state statePtr, windowExtent state statePtr)] ∧
    ∃ plan : WrappedPlan encoded decoded,
      SemanticCoherence state strm statePtr encoded decoded plan

def SemanticContinuationFrame (decodes : DecodeRelation)
    (before after : Globals) (strm : Int) : Prop :=
  ∀ encoded decoded,
    SemanticContinuationFor decodes before strm encoded decoded →
      SemanticContinuationFor decodes after strm encoded decoded

/-- At a successful terminal return, every fixed semantic continuation from
the call boundary has reached its own complete encoded/decoded stream. -/
def SemanticTerminalFrame (decodes : DecodeRelation)
    (before after : Globals) (strm : Int) : Prop :=
  ∀ encoded decoded,
    SemanticContinuationFor decodes before strm encoded decoded →
      CompletedStream after strm encoded decoded

/-- The canonical arena layout places the private inflate state after the
`z_stream`, and any allocated sliding window after that state. -/
def OrderedInternalStorage (state : Globals) (strm : Int) : Prop :=
  ∃ statePtr,
    PutByte.cell state (strm + ZStream.state) = statePtr ∧
    strm + ZStream.size ≤ statePtr ∧
    (windowBase state statePtr = 0 ∨
      statePtr + InflateState.size ≤ windowBase state statePtr)

/-- Rejected API states remain in the domain so their exact error behavior is
also verified.  -/
def Ready (decodes : DecodeRelation) (state : Globals) (strm : Int) : Prop :=
  InflateStateCheck.Ready state strm ∧
    (Rejected state strm ∨
      (StaticReady state strm ∧ SemanticContinuation decodes state strm ∧
        OrderedInternalStorage state strm))

def consumed (before after : Globals) (strm : Int) : Int :=
  BV.norm 32 (PutByte.cell before (strm + ZStream.availIn)) -
    BV.norm 32 (PutByte.cell after (strm + ZStream.availIn))

def produced (before after : Globals) (strm : Int) : Int :=
  BV.norm 32 (PutByte.cell before (strm + ZStream.availOut)) -
    BV.norm 32 (PutByte.cell after (strm + ZStream.availOut))

/-- Regions owned by the caller before the `z_stream` are preserved, except
for the output prefix explicitly produced by this call.  Internal inflate
storage is ordered after `strm`, and fresh windows come from the later arena. -/
def PrefixRegionFrame (before after : Globals) (strm : Int) : Prop :=
  ∀ base length,
    RegionValid before base length →
      base + length ≤ strm →
        Disjoint base length (PutByte.cell before (strm + ZStream.nextOut))
            (produced before after strm) →
          RegionValid after base length ∧
            region after base length = region before base length

def AddressIn (address base length : Int) : Prop :=
  base ≤ address ∧ address < base + length

def WriteFootprint (before after : Globals) (strm address : Int) : Prop :=
  let statePtr := PutByte.cell before (strm + ZStream.state)
  AddressIn address strm ZStream.size ∨
    AddressIn address statePtr InflateState.size ∨
    AddressIn address (PutByte.cell before (strm + ZStream.nextOut))
      (produced before after strm) ∨
    AddressIn address (windowBase before statePtr) (windowExtent before statePtr) ∨
    AddressIn address (windowBase after statePtr) (windowExtent after statePtr) ∨
    AddressIn address (before.vars "heap_top") 32 ∨
    AddressIn address (before.vars "heap_top")
      (after.vars "heap_top" - before.vars "heap_top")

def ExactMemoryFrame (before after : Globals) (strm : Int) : Prop :=
  (∀ name, name ≠ "heap_top" → after.vars name = before.vars name) ∧
    (∀ name, name ≠ "mem" → after.arrs name = before.arrs name) ∧
    (memory after).length = (memory before).length ∧
    before.vars "heap_top" ≤ after.vars "heap_top" ∧
    (∀ address, ¬ WriteFootprint before after strm address →
      PutByte.cell after address = PutByte.cell before address)

/-- Caller-owned geometry of one complete encoded stream, including bytes in
trailing chunks that have not yet been exposed through `availIn`. -/
def CompleteInputLayout (state : Globals) (strm : Int)
    (encoded : List Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  let length := Int.ofNat encoded.length
  GenBitlen.UserRegion state (inputBase state strm) length ∧
    PairwiseDisjoint
      [(strm, ZStream.size),
       (inputBase state strm, length),
       (outputBase state strm, outputExtent state strm),
       (statePtr, InflateState.size),
       (windowBase state statePtr, windowExtent state statePtr)]

/-- Caller-owned geometry of a complete output buffer.  The explicit encoded
input keeps the two full buffers separated even when only one 32-bit output
chunk is currently exposed through `availOut`. -/
def CompleteOutputLayout (state : Globals) (strm : Int)
    (encoded : List Int) (capacity : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  GenBitlen.UserRegion state (outputBase state strm) capacity ∧
    PairwiseDisjoint
      [(strm, ZStream.size),
       (inputBase state strm, Int.ofNat encoded.length),
       (outputBase state strm, capacity),
       (statePtr, InflateState.size),
       (windowBase state statePtr, windowExtent state statePtr)]

/-- The full input layout is transported together with its bytes so repeated
calls keep referring to the same caller-owned encoded stream. -/
def SemanticInputFrame (decodes : DecodeRelation)
    (before after : Globals) (strm : Int) : Prop :=
  ∀ encoded decoded,
    decodes encoded decoded →
      region before (inputBase before strm) (Int.ofNat encoded.length) = encoded →
        CompleteInputLayout before strm encoded →
          region after (inputBase before strm) (Int.ofNat encoded.length) = encoded ∧
            CompleteInputLayout after strm encoded

/-- Preserve the caller's complete output allocation and its separation from
the semantic input while the exposed `availOut` chunk changes. -/
def SemanticOutputFrame (decodes : DecodeRelation)
    (before after : Globals) (strm : Int) : Prop :=
  ∀ encoded decoded capacity,
    decodes encoded decoded →
      region before (inputBase before strm) (Int.ofNat encoded.length) = encoded →
        CompleteOutputLayout before strm encoded capacity →
          CompleteOutputLayout after strm encoded capacity

def Post (decodes : DecodeRelation)
    (before after : Globals) (strm result : Int) : Prop :=
  (Rejected before strm →
    result = Constants.Z_STREAM_ERROR ∧ after = before) ∧
  (¬ Rejected before strm →
    let beforeInput := BV.norm 32 (PutByte.cell before (strm + ZStream.availIn))
    let beforeOutput := BV.norm 32 (PutByte.cell before (strm + ZStream.availOut))
    let usedInput := consumed before after strm
    let usedOutput := produced before after strm
    ExactMemoryFrame before after strm ∧
      PrefixRegionFrame before after strm ∧
      PutByte.cell after (strm + ZStream.state) =
        PutByte.cell before (strm + ZStream.state) ∧
      SemanticInputFrame decodes before after strm ∧
      SemanticOutputFrame decodes before after strm ∧ ValidResult result ∧
      UInt32 (PutByte.cell after (strm + ZStream.availIn)) ∧
      UInt32 (PutByte.cell after (strm + ZStream.availOut)) ∧
      0 ≤ usedInput ∧ usedInput ≤ beforeInput ∧
      0 ≤ usedOutput ∧ usedOutput ≤ beforeOutput ∧
      PutByte.cell after (strm + ZStream.nextIn) =
        PutByte.cell before (strm + ZStream.nextIn) + usedInput ∧
      PutByte.cell after (strm + ZStream.nextOut) =
        PutByte.cell before (strm + ZStream.nextOut) + usedOutput ∧
      PutByte.cell after (strm + ZStream.totalIn) = inputTotal before strm + usedInput ∧
      PutByte.cell after (strm + ZStream.totalOut) = outputTotal before strm + usedOutput ∧
      region after (inputBase before strm) (inputExtent before strm) =
        region before (inputBase before strm) (inputExtent before strm) ∧
      ByteString
        (region after (outputBase before strm) (outputTotal after strm)) ∧
      (result = Constants.Z_OK → Ready decodes after strm) ∧
      (result = Constants.Z_OK → ¬ Rejected after strm) ∧
      (result = Constants.Z_OK →
        SemanticContinuationFrame decodes before after strm) ∧
      (result ≠ Constants.Z_OK → InflateEnd.exactSpec.pre [strm] after) ∧
      (result = Constants.Z_STREAM_END →
        decodes
          (region before (inputBase before strm) (inputTotal after strm))
          (region after (outputBase before strm) (outputTotal after strm))) ∧
      (result = Constants.Z_STREAM_END →
        SemanticTerminalFrame decodes before after strm))

/-- Modes in which a valid encoded continuation can still make successful
progress.  The one-buffer round-trip wrapper must exclude them. -/
def LiveMode (state : Globals) (strm : Int) : Prop :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  mode state statePtr ≠ InflateState.BAD ∧
    mode state statePtr ≠ InflateState.MEM ∧
    mode state statePtr ≠ InflateState.SYNC

/-- This fixes the complete encoded and decoded
streams, exposes a nonempty chunk whenever semantic work remains, and rules
out terminal error modes. -/
def RoundTripReady (decodes : DecodeRelation) (state : Globals)
    (stream capacity : Int) (encoded decoded : List Int) : Prop :=
  Ready decodes state stream ∧
    ¬ Rejected state stream ∧
    SemanticContinuationFor decodes state stream encoded decoded ∧
    CompleteInputLayout state stream encoded ∧
    CompleteOutputLayout state stream encoded capacity ∧
    Int.ofNat decoded.length ≤ capacity ∧
    (PutByte.cell state (stream + ZStream.totalIn) < Int.ofNat encoded.length →
      0 < BV.norm 32 (PutByte.cell state (stream + ZStream.availIn))) ∧
    (PutByte.cell state (stream + ZStream.totalOut) < Int.ofNat decoded.length →
      0 < BV.norm 32 (PutByte.cell state (stream + ZStream.availOut))) ∧
    LiveMode state stream

/-- A successful suspension
returns a live continuation, while terminal success needs no continuation. -/
def RoundTripPost (decodes : DecodeRelation)
    (before after : Globals) (stream result : Int) : Prop :=
  Post decodes before after stream result ∧
    (result = Constants.Z_OK ∨ result = Constants.Z_STREAM_END) ∧
    (result = Constants.Z_OK → LiveMode after stream)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Inflate
end
