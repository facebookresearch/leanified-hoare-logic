-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code

/-
An executable mathematical decoder for the zlib (RFC 1950) wrapper and all
three DEFLATE (RFC 1951) block forms.

It operates only on immutable lists of natural numbers.  -/

namespace LHL.Bench.Clib.Zlib.ZlibFormat

def byteOk (value : Int) : Bool := decide (0 ≤ value ∧ value < 256)

def bytesOfInts (values : List Int) : Option (List Nat) :=
  if values.all byteOk then some (values.map Int.toNat) else none

def byteBits (byte : Nat) : List Nat :=
  (List.range 8).map fun shift => byte / 2 ^ shift % 2

def bitsOfBytes (bytes : List Nat) : List Nat := bytes.flatMap byteBits

structure Reader where
  bits : List Nat
  pos : Nat

def Reader.readBit (reader : Reader) : Option (Nat × Reader) := do
  let bit ← reader.bits[reader.pos]?
  guard (bit ≤ 1)
  pure (bit, { reader with pos := reader.pos + 1 })

def Reader.readBits : Nat → Reader → Option (Nat × Reader)
  | 0, reader => some (0, reader)
  | count + 1, reader => do
      let (low, next) ← reader.readBit
      let (high, final) ← readBits count next
      pure (low + 2 * high, final)

def Reader.alignByte (reader : Reader) : Reader :=
  { reader with pos := reader.pos + (8 - reader.pos % 8) % 8 }

def Reader.readBytes : Nat → Reader → Option (List Nat × Reader)
  | 0, reader => some ([], reader)
  | count + 1, reader => do
      let (byte, next) ← reader.readBits 8
      let (rest, final) ← readBytes count next
      pure (byte :: rest, final)

def countLength (lengths : List Nat) (width : Nat) : Nat :=
  (lengths.filter (fun length => length == width)).length

/-- The first canonical Huffman code of a given width, from RFC 1951 §3.2.2. -/
def firstCode (lengths : List Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | width + 2 =>
      (firstCode lengths (width + 1) + countLength lengths (width + 1)) * 2

def previousOfLength (lengths : List Nat) (symbol width : Nat) : Nat :=
  ((lengths.take symbol).filter (fun length => length == width)).length

def canonicalCode (lengths : List Nat) (symbol : Nat) : Nat :=
  let width := lengths.getD symbol 0
  firstCode lengths width + previousOfLength lengths symbol width

def reverseBits : Nat → Nat → Nat
  | _, 0 => 0
  | value, width + 1 => value % 2 * 2 ^ width + reverseBits (value / 2) width

def symbolFor (lengths : List Nat) (width observed : Nat) : Option Nat :=
  (List.range lengths.length).find? fun symbol =>
    lengths.getD symbol 0 == width &&
      reverseBits (canonicalCode lengths symbol) width == observed

def remainingCodeSpace (lengths : List Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, space => some space
  | fuel + 1, width, space =>
      let available := space * 2
      let used := countLength lengths width
      if used ≤ available then
        remainingCodeSpace lengths fuel (width + 1) (available - used)
      else none

def maxCodeLength (lengths : List Nat) : Nat := lengths.foldl max 0

/-- RFC canonical trees must not be oversubscribed.  Code-length alphabets are
complete; literal and distance alphabets may use zlib's permitted one-bit,
one-symbol incomplete form. -/
def validCodeLengths (lengths : List Nat) (allowSingle : Bool) : Bool :=
  let maximum := maxCodeLength lengths
  maximum ≤ 15 && 0 < maximum &&
    match remainingCodeSpace lengths maximum 1 1 with
    | none => false
    | some space => space = 0 || (allowSingle && maximum = 1)

/- Keeping the accumulated low-first code explicit makes bit order reviewable.
`decodeSymbol` remains the format API. -/
def decodeSymbolLoop (lengths : List Nat) : Nat → Nat → Nat → Reader →
    Option (Nat × Reader)
  | 0, _, _, _ => none
  | fuel + 1, width, observed, reader => do
      let (bit, next) ← reader.readBit
      let value := observed + bit * 2 ^ width
      match symbolFor lengths (width + 1) value with
      | some symbol => pure (symbol, next)
      | none => decodeSymbolLoop lengths fuel (width + 1) value next

def decodeSymbol (lengths : List Nat) (reader : Reader) : Option (Nat × Reader) :=
  decodeSymbolLoop lengths 15 0 0 reader

def fixedLiteralLengths : List Nat :=
  (List.range 288).map fun symbol =>
    if symbol < 144 then 8 else if symbol < 256 then 9 else if symbol < 280 then 7 else 8

def fixedDistanceLengths : List Nat := List.replicate 32 5

def codeLengthOrder : List Nat :=
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

def setAtD (values : List Nat) (index value : Nat) : List Nat :=
  if index < values.length then values.set index value else values

/-- Read the code-length alphabet in RFC 1951's permutation order.  `readDynamicTrees` remains the API used
by the executable decoder. -/
def readCodeLengthAlphabet : Nat → Nat → Reader → List Nat →
    Option (List Nat × Reader)
  | 0, _, reader, lengths => some (lengths, reader)
  | count + 1, orderIndex, reader, lengths => do
      let (width, next) ← reader.readBits 3
      let symbol := codeLengthOrder.getD orderIndex 0
      readCodeLengthAlphabet count (orderIndex + 1) next (setAtD lengths symbol width)

/-- Append a decoded run without crossing the advertised tree-size limit. -/
def appendRepeated (values : List Nat) (value count limit : Nat) : Option (List Nat) :=
  if values.length + count ≤ limit then some (values ++ List.replicate count value) else none

/-- Decode the literal/distance code lengths encoded with the HCLEN alphabet.
-/
def readEncodedLengths (alphabet : List Nat) (limit : Nat) : Nat → Reader →
    List Nat → Option (List Nat × Reader)
  | 0, _, _ => none
  | fuel + 1, reader, values =>
      if values.length = limit then some (values, reader)
      else do
        let (symbol, next) ← decodeSymbol alphabet reader
        if symbol ≤ 15 then
          readEncodedLengths alphabet limit fuel next (values ++ [symbol])
        else if symbol = 16 then do
          guard (!values.isEmpty)
          let (extra, final) ← next.readBits 2
          let extended ← appendRepeated values (values.getLastD 0) (extra + 3) limit
          readEncodedLengths alphabet limit fuel final extended
        else if symbol = 17 then do
          let (extra, final) ← next.readBits 3
          let extended ← appendRepeated values 0 (extra + 3) limit
          readEncodedLengths alphabet limit fuel final extended
        else if symbol = 18 then do
          let (extra, final) ← next.readBits 7
          let extended ← appendRepeated values 0 (extra + 11) limit
          readEncodedLengths alphabet limit fuel final extended
        else none

def readDynamicTrees (reader : Reader) : Option (List Nat × List Nat × Reader) := do
  let (hlitExtra, r1) ← reader.readBits 5
  let (hdistExtra, r2) ← r1.readBits 5
  let (hclenExtra, r3) ← r2.readBits 4
  let hlit := hlitExtra + 257
  let hdist := hdistExtra + 1
  let hclen := hclenExtra + 4
  -- RFC 1951 reserves HLIT values 30/31 and distance codes 30/31.  The C
  -- inflate implementation rejects these counts before reading the trees.
  guard (hlit ≤ 286)
  guard (hdist ≤ 30)
  let (alphabet, r4) ← readCodeLengthAlphabet hclen 0 r3 (List.replicate 19 0)
  guard (validCodeLengths alphabet false)
  let (lengths, final) ← readEncodedLengths alphabet (hlit + hdist)
    (r4.bits.length + 1) r4 []
  let literal := lengths.take hlit
  let distance := (lengths.drop hlit).take hdist
  guard (literal.getD 256 0 ≠ 0)
  guard (validCodeLengths literal true)
  guard (validCodeLengths distance true)
  pure (literal, distance, final)

def lengthBase : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
   35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]

def lengthExtra : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
   3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

def distanceBase : List Nat :=
  [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
   257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145,
   8193, 12289, 16385, 24577]

def distanceExtra : List Nat :=
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
   7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

def copyDistance : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, output => some output
  | count + 1, distance, output => do
      guard (0 < distance ∧ distance ≤ output.length)
      let byte := output.getD (output.length - distance) 0
      copyDistance count distance (output ++ [byte])

def decodeCompressed (literal distance : List Nat) : Nat → Reader → List Nat →
    Option (List Nat × Reader)
  | 0, _, _ => none
  | fuel + 1, reader, output => do
      let (symbol, next) ← decodeSymbol literal reader
      if symbol < 256 then
        decodeCompressed literal distance fuel next (output ++ [symbol])
      else if symbol = 256 then pure (output, next)
      else do
        guard (symbol ≤ 285)
        let lengthIndex := symbol - 257
        let baseLength := lengthBase.getD lengthIndex 0
        let lengthBits := lengthExtra.getD lengthIndex 0
        let (lengthOffset, afterLength) ← next.readBits lengthBits
        let (distanceSymbol, afterSymbol) ← decodeSymbol distance afterLength
        guard (distanceSymbol < 30)
        let baseDistance := distanceBase.getD distanceSymbol 0
        let distanceBits := distanceExtra.getD distanceSymbol 0
        let (distanceOffset, final) ← afterSymbol.readBits distanceBits
        let copied ← copyDistance (baseLength + lengthOffset)
          (baseDistance + distanceOffset) output
        decodeCompressed literal distance fuel final copied

def decodeStored (reader : Reader) (output : List Nat) :
    Option (List Nat × Reader) := do
  let aligned := reader.alignByte
  let (length, r1) ← aligned.readBits 16
  let (complement, r2) ← r1.readBits 16
  guard (length ^^^ complement = 65535)
  let (bytes, final) ← r2.readBytes length
  pure (output ++ bytes, final)

def decodeBlocks : Nat → Reader → List Nat → Option (List Nat × Reader)
  | 0, _, _ => none
  | fuel + 1, reader, output => do
      let (finalFlag, r1) ← reader.readBits 1
      let (blockType, r2) ← r1.readBits 2
      let (nextOutput, nextReader) ←
        if blockType = 0 then decodeStored r2 output
        else if blockType = 1 then
          decodeCompressed fixedLiteralLengths fixedDistanceLengths (r2.bits.length + 1) r2 output
        else if blockType = 2 then do
          let (literal, distance, afterTrees) ← readDynamicTrees r2
          decodeCompressed literal distance (afterTrees.bits.length + 1) afterTrees output
        else none
      if finalFlag = 1 then pure (nextOutput, nextReader)
      else if finalFlag = 0 then decodeBlocks fuel nextReader nextOutput
      else none

/-- Decode exactly one byte-delimited RFC 1951 stream.  Only the unused high
bits of its final byte may remain; an additional payload byte is rejected. -/
def decodeDeflateBytes (payload : List Nat) : Option (List Nat) := do
  let bits := bitsOfBytes payload
  let (plain, final) ← decodeBlocks (bits.length + 1) { bits := bits, pos := 0 } []
  guard ((final.pos + 7) / 8 = payload.length)
  pure plain

def adlerStep (sums : Nat × Nat) (byte : Nat) : Nat × Nat :=
  let next := (sums.1 + byte) % 65521
  (next, (sums.2 + next) % 65521)

def adlerSums (initial : Nat × Nat) (bytes : List Nat) : Nat × Nat :=
  bytes.foldl adlerStep initial

def adler32 (bytes : List Nat) : Nat :=
  let sums := adlerSums (1, 0) bytes
  sums.2 * 65536 + sums.1

def decodeBytes (bytes : List Nat) : Option (List Nat) := do
  guard (6 ≤ bytes.length)
  let cmf := bytes.getD 0 0
  let flg := bytes.getD 1 0
  guard (cmf % 16 = 8)
  guard (cmf / 16 ≤ 7)
  guard ((cmf * 256 + flg) % 31 = 0)
  guard (flg / 32 % 2 = 0) -- preset dictionaries require an external input
  let payloadLength := bytes.length - 6
  let payload := (bytes.drop 2).take payloadLength
  let trailer := bytes.drop (2 + payloadLength)
  let expected := trailer.getD 0 0 * 16777216 + trailer.getD 1 0 * 65536 +
    trailer.getD 2 0 * 256 + trailer.getD 3 0
  let plain ← decodeDeflateBytes payload
  guard (adler32 plain = expected)
  pure plain

def decode (encoded : List Int) : Option (List Int) := do
  let bytes ← bytesOfInts encoded
  let plain ← decodeBytes bytes
  pure (plain.map Int.ofNat)

/-- Independent RFC relation consumed by the implementation contracts. -/
def Decodes : List Int → List Int → Prop :=
  fun encoded plain => decode encoded = some plain

end LHL.Bench.Clib.Zlib.ZlibFormat
