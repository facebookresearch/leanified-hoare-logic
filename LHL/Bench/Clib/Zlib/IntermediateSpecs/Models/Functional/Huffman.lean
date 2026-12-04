-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Output
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BuildTree
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenCodes
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Tokens
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthCode
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DistanceCode

/-!
# Functional models: tokens, Huffman codes and blocks

The compressor buffers LZ77 tokens (`DeflateSlow.LzToken`: a literal byte or a
copy of `length` bytes from `distance` back) in `sym_buf`
(`DeflateSlow.BufferedTokens`), counts their symbols in the trees'
frequency fields (`Histogram`), and emits a block for them. This module
states what is emitted, against RFC 1951:

* `codeBits lengths symbol`: the canonical Huffman code of `symbol` for the
  code lengths `lengths`, most significant bit first (RFC 1951, 3.2.2);
* `tokenBits`, `blockBody`: a compressed block's body in a given code
  (literal/length symbol, extra bits, distance symbol, extra bits; then
  END_BLOCK, symbol 256);
* `lengthRuns`: zlib's run-length encoding of a code-length sequence with the
  code-length alphabet 0..18 (RFC 1951, 3.2.7), the choice `scan_tree` and
  `send_tree` make; `runBits` its transmission;
* `dynamicHeader`: the header of a dynamic block after its three type bits;
* `storedBlock`: a stored block after its three type bits;
* `TreeCodes`: a tree holds the canonical codes of its lengths
  (`gen_codes`' result), so its entries transmit `codeBits`;
* `PrefixFits`: emitting the tokens never overwrites a symbol not yet read
  (`pending_buf` and `sym_buf` overlap, `deflate.c:457`).
-/

open LHL.Bench.Clib.Zlib.TCB
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Huffman
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
open LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional
open LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
/-! ## Trees -/

/-- The code length of `symbol` in the tree at `tree` (its `Len` field). -/
def lengthOf (s : Globals) (tree : Int) (symbol : Nat) : Nat :=
  GenBitlen.nodeLength s tree (Int.ofNat symbol)

/-- The code lengths of the first `count` symbols of the tree at `tree`. -/
def lengths (s : Globals) (tree : Int) (count : Nat) : List Nat :=
  (List.range count).map (lengthOf s tree)

/-- The bits the tree's entry for `symbol` transmits: its `Len` low bits of its
`Code` field, least significant first (`send_code`). -/
def entryBits (s : Globals) (tree : Int) (symbol : Nat) : List Nat :=
  lsbBits (GenCodes.nodeCode s tree (Int.ofNat symbol)).toNat (lengthOf s tree symbol)

/-- RFC 1951's canonical Huffman code of `symbol` for the code lengths
`lengths`, in transmission order (most significant bit first); empty for a
symbol of length zero. -/
def codeBits (lengths : List Nat) (symbol : Nat) : List Nat :=
  msbBits (ZlibFormat.canonicalCode lengths symbol) (lengths.getD symbol 0)

/-- The tree's first `count` entries hold the canonical codes of its lengths,
bit-reversed as `gen_codes` stores them, with lengths of at most 15 bits. -/
def TreeCodes (s : Globals) (tree : Int) (count : Nat) : Prop :=
  ∀ symbol, symbol < count →
    lengthOf s tree symbol ≤ 15 ∧
      (lengthOf s tree symbol ≠ 0 →
        GenCodes.nodeCode s tree (Int.ofNat symbol) =
          Int.ofNat (ZlibFormat.reverseBits
            (ZlibFormat.canonicalCode (lengths s tree count) symbol)
            (lengthOf s tree symbol)))

/-! ## Tokens and symbols -/

/-- The literal/length symbol of a copy length (257 to 285). -/
def lengthSymbol (length : Nat) : Nat := 257 + LengthCode.codeOfLength length

/-- The distance symbol of a copy distance (0 to 29). -/
def distanceSymbol (distance : Nat) : Nat := DistanceCode.codeOfDistance distance

/-- The extra bits of a copy length. -/
def lengthExtraBits (length : Nat) : List Nat :=
  let code := LengthCode.codeOfLength length
  lsbBits (length - ZlibFormat.lengthBase.getD code 0) (ZlibFormat.lengthExtra.getD code 0)

/-- The extra bits of a copy distance. -/
def distanceExtraBits (distance : Nat) : List Nat :=
  let code := DistanceCode.codeOfDistance distance
  lsbBits (distance - ZlibFormat.distanceBase.getD code 0)
    (ZlibFormat.distanceExtra.getD code 0)

/-- The literal/length symbol a token is sent with. -/
def literalSymbol : LzToken → Nat
  | .literal byte => byte
  | .copy length _ => lengthSymbol length

/-- One token in the codes `literal` (literal/length alphabet) and `distance`. -/
def tokenBits (literal distance : Nat → List Nat) : LzToken → List Nat
  | .literal byte => literal byte
  | .copy length dist =>
      literal (lengthSymbol length) ++ lengthExtraBits length ++
        distance (distanceSymbol dist) ++ distanceExtraBits dist

/-- A compressed block's body: the tokens, then END_BLOCK. -/
def blockBody (literal distance : Nat → List Nat) (tokens : List LzToken) : List Nat :=
  tokens.flatMap (tokenBits literal distance) ++ literal 256

/-- The bits of a token in the fixed codes (RFC 1951, 3.2.6). -/
def fixedTokenBits : LzToken → List Nat :=
  tokenBits (codeBits ZlibFormat.fixedLiteralLengths)
    (codeBits ZlibFormat.fixedDistanceLengths)

/-- The bits of a token in the codes of the trees at `ltree` and `dtree`. -/
def treeTokenBits (s : Globals) (ltree dtree : Int) : LzToken → List Nat :=
  tokenBits (codeBits (lengths s ltree 286)) (codeBits (lengths s dtree 30))

/-- The token `_tr_tally(s, dist, lc)` records: a literal `lc` when `dist` is
zero, else a copy of `lc + 3` bytes from `dist` back. -/
def tallyToken (dist lc : Int) : LzToken :=
  if dist = 0 then .literal lc.toNat else .copy (lc.toNat + 3) dist.toNat

/-- How many tokens a symbol of the literal/length alphabet sends. -/
def literalUses (tokens : List LzToken) (symbol : Nat) : Nat :=
  (tokens.filter fun token => literalSymbol token = symbol).length

/-- How many copies a distance symbol sends. -/
def distanceUses (tokens : List LzToken) (symbol : Nat) : Nat :=
  (tokens.filter fun token => match token with
    | .literal _ => false
    | .copy _ dist => distanceSymbol dist = symbol).length

/-! ## Block statistics -/

def literalTree (p : Int) : Int := p + DeflateState.dynLtree
def distanceTree (p : Int) : Int := p + DeflateState.dynDtree
def bitLengthTree (p : Int) : Int := p + DeflateState.blTree

/-- The frequency of `symbol` in the tree at `tree` (its `Freq` field). -/
def freq (s : Globals) (tree : Int) (symbol : Nat) : Nat := BuildTree.freqOf s tree symbol

/-- The literal/length and distance frequencies count the tokens' symbols, and
END_BLOCK once. -/
def Histogram (s : Globals) (p : Int) (tokens : List LzToken) : Prop :=
  (∀ symbol, symbol < 286 →
      freq s (literalTree p) symbol =
        literalUses tokens symbol + if symbol = 256 then 1 else 0) ∧
    ∀ symbol, symbol < 30 → freq s (distanceTree p) symbol = distanceUses tokens symbol

def symNext (s : Globals) (p : Int) : Int := field s p DeflateState.symNext
def symEnd (s : Globals) (p : Int) : Int := field s p DeflateState.symEnd
def symBuf (s : Globals) (p : Int) : Int := field s p DeflateState.symBuf
def litBufsize (s : Globals) (p : Int) : Int := field s p DeflateState.litBufsize
def matchCount (s : Globals) (p : Int) : Int := field s p DeflateState.matchesField
def optLen (s : Globals) (p : Int) : Int := field s p DeflateState.optLen
def staticLen (s : Globals) (p : Int) : Int := field s p DeflateState.staticLen

/-- A block with nothing in it yet: no buffered symbol, every frequency zero
but END_BLOCK's (each block sends it once), the cost counters and the match
count zero; the literal/length and distance frequency cells hold their 16-bit
values (`init_block` stores them), as `_tr_flush_block`'s cost accounting reads
them (`GenBitlen.RawFrequenciesNormalized`). -/
structure FreshBlock (s : Globals) (p : Int) : Prop where
  literal : ∀ symbol, symbol < 286 →
    freq s (literalTree p) symbol = if symbol = 256 then 1 else 0
  distance : ∀ symbol, symbol < 30 → freq s (distanceTree p) symbol = 0
  bitLength : ∀ symbol, symbol < 19 → freq s (bitLengthTree p) symbol = 0
  empty : symNext s p = 0
  optLen : optLen s p = 0
  staticLen : staticLen s p = 0
  matchCount : matchCount s p = 0
  raw : GenBitlen.RawFrequenciesNormalized s (literalTree p) 285 ∧
    GenBitlen.RawFrequenciesNormalized s (distanceTree p) 29

/-- The `Freq` fields of the first `count` entries of the tree at `tree`. -/
def FreqCell (tree : Int) (count : Nat) (index : Nat) : Prop :=
  ∃ symbol, symbol < count ∧ At (tree + 2 * Int.ofNat symbol) index

/-- The cells `init_block` resets: the three trees' frequencies, the cost
counters, the symbol count and the match count. -/
def BlockStatCells (p : Int) (index : Nat) : Prop :=
  FreqCell (literalTree p) 286 index ∨ FreqCell (distanceTree p) 30 index ∨
    FreqCell (bitLengthTree p) 19 index ∨ At (p + DeflateState.optLen) index ∨
    At (p + DeflateState.staticLen) index ∨ At (p + DeflateState.symNext) index ∨
    At (p + DeflateState.matchesField) index

/-- The cells of the three trees and the tree-building workspace, from
`dyn_ltree` to the end of `depth` (`deflate.h`'s declaration order). -/
def TreeCells (p : Int) (index : Nat) : Prop :=
  Span (p + DeflateState.dynLtree) (DeflateState.symBuf - DeflateState.dynLtree) index

/-! ## Code-length runs (`scan_tree`, `send_tree`) -/

/-- The literal/length or the distance tree of the state at `statePtr`, with
its largest code `maxCode` in range and lengths of at most 15 bits. -/
def CodeLengths (state : Globals) (statePtr tree maxCode : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧ 0 ≤ maxCode ∧
    ((tree = literalTree statePtr ∧ maxCode < 286) ∨
      (tree = distanceTree statePtr ∧ maxCode < 30)) ∧
    ∀ symbol, symbol ≤ maxCode.toNat → lengthOf state tree symbol ≤ 15

/-- The symbols zlib sends for one run of `count` lengths `current`, the
previous run's length being `previous` (`none` before the first run): the
lengths themselves when the run is shorter than `minCount`, else a repeat code
16 (previous length 3 to 6 times, after one explicit length if it differs),
17 (3 to 10 zeros) or 18 (11 to 138 zeros), each with its extra value. -/
def runSymbols (previous : Option Nat) (current count minCount : Nat) :
    List (Nat × Nat) :=
  if count < minCount then List.replicate count (current, 0)
  else if current ≠ 0 then
    if previous ≠ some current then [(current, 0), (16, count - 4)]
    else [(16, count - 3)]
  else if count ≤ 10 then [(17, count - 3)]
  else [(18, count - 11)]

/-- The run bounds zlib uses after a run of `current` followed by `next`
(`none` at the end): `(max_count, min_count)`. -/
def runBounds (current : Nat) (next : Option Nat) : Nat × Nat :=
  if next = some 0 then (138, 3) else if next = some current then (6, 3) else (7, 4)

/-- zlib's run choice over the remaining lengths. -/
def runsFrom : Option Nat → Nat → Nat → Nat → List Nat → List (Nat × Nat)
  | _, _, _, _, [] => []
  | previous, count, maxCount, minCount, current :: rest =>
      if count + 1 < maxCount ∧ rest.head? = some current then
        runsFrom previous (count + 1) maxCount minCount rest
      else
        runSymbols previous current (count + 1) minCount ++
          runsFrom (some current) 0 (runBounds current rest.head?).1
            (runBounds current rest.head?).2 rest

/-- The code-length symbols (0 to 18, with their extra values) zlib sends for
a code-length sequence. -/
def lengthRuns (lens : List Nat) : List (Nat × Nat) :=
  match lens with
  | [] => []
  | first :: _ =>
      if first = 0 then runsFrom none 0 138 3 lens else runsFrom none 0 7 4 lens

/-- How often a code-length symbol occurs in a run encoding. -/
def runUses (runs : List (Nat × Nat)) (symbol : Nat) : Nat :=
  (runs.filter fun run => run.1 = symbol).length

/-- One code-length symbol in the code `code`, then its extra bits. -/
def runBits (code : Nat → List Nat) : Nat × Nat → List Nat
  | (symbol, extra) =>
      code symbol ++
        if symbol = 16 then lsbBits extra 2
        else if symbol = 17 then lsbBits extra 3
        else if symbol = 18 then lsbBits extra 7
        else []

/-- The bit-length tree's lengths in RFC 1951's transmission order. -/
def bitLengthsInOrder (blLengths : List Nat) (count : Nat) : List Nat :=
  (ZlibFormat.codeLengthOrder.take count).map fun symbol => blLengths.getD symbol 0

/-- A dynamic block's header after its three type bits (RFC 1951, 3.2.7):
HLIT, HDIST, HCLEN, the code-length code lengths, then the literal/length and
distance code lengths, run-length encoded in the code-length code. -/
def dynamicHeader (blLengths literalLengths distanceLengths : List Nat)
    (blCount : Nat) : List Nat :=
  lsbBits (literalLengths.length - 257) 5 ++ lsbBits (distanceLengths.length - 1) 5 ++
    lsbBits (blCount - 4) 4 ++
    (bitLengthsInOrder blLengths blCount).flatMap (fun len => lsbBits len 3) ++
    (lengthRuns literalLengths).flatMap (runBits (codeBits blLengths)) ++
    (lengthRuns distanceLengths).flatMap (runBits (codeBits blLengths))

/-- A stored block after its three type bits, `offset` being the stream's bit
length before them: zero bits to the byte boundary, LEN, NLEN, the bytes
(RFC 1951, 3.2.4). -/
def storedBlock (offset : Nat) (data : List Nat) : List Nat :=
  List.replicate ((8 - (offset + 3) % 8) % 8) 0 ++
    lsbBits data.length 16 ++ lsbBits (65535 - data.length) 16 ++
    ZlibFormat.bitsOfBytes data

/-! ## The `pending_buf`/`sym_buf` overlay -/

end LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Huffman
