-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.CompressDynamicBlock

/-!
# Functional models: LZ77 tokens and the cumulative deflate stream

The token and stream vocabulary of `deflate_slow`'s round-trip contract,
moved here unchanged (same names, in namespace `IntermediateSpecs.DeflateSlow`)
so that the functional contracts (`Models/Functional/`) can use it without
importing `Models/DeflateSlow.lean`, whose closure reaches transcription-level
contracts: `LzToken`, `expandTokens`, the symbol-buffer view
`BufferedTokens`, the block step `EmitsBlock`, the block sequence
`DeflateSemanticTrace.ProducerHistory`, and the cumulative stream
`continuation` with `consumedInput` and `publicOutput`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
open LHL.Bench.Clib.Zlib.ZlibFormat
/-- The range predicate for an untrusted natural-number byte. -/
def NatByte (value : Nat) : Prop := value < 256

/-- The range predicate for an untrusted integer byte. -/
def IntByte (value : Int) : Prop := 0 ≤ value ∧ value < 256

def NatBytes (values : List Nat) : Prop := ∀ value ∈ values, NatByte value

def IntBytes (values : List Int) : Prop := ∀ value ∈ values, IntByte value

/-- The inverse map on lists satisfying `IntBytes`. -/
def intsToNats (values : List Int) : List Nat := values.map Int.toNat

/-- Base of the complete input supplied since stream initialization.  zlib
advances `next_in` by exactly `total_in`, so the base remains reconstructible
across every 32-bit chunk exposed by `compress2`. -/
def inputBase (state : Globals) (strm : Int) : Int :=
  PutByte.cell state (strm + ZStream.nextIn) -
    PutByte.cell state (strm + ZStream.totalIn)

/-- Base of the complete output produced since stream initialization. -/
def outputBase (state : Globals) (strm : Int) : Int :=
  PutByte.cell state (strm + ZStream.nextOut) -
    PutByte.cell state (strm + ZStream.totalOut)

inductive LzToken where
  | literal (byte : Nat)
  | copy (length distance : Nat)
  deriving DecidableEq, Repr

def LzToken.Valid : LzToken → Prop
  | .literal byte => byte < 256
  | .copy length distance =>
      3 ≤ length ∧ length ≤ 258 ∧ 1 ≤ distance ∧ distance ≤ 32768

/-- Apply one token to the already-produced history.  -/
def LzToken.expand (token : LzToken) (history : List Nat) : Option (List Nat) :=
  match token with
  | .literal byte => some (history ++ [byte])
  | .copy length distance => copyDistance length distance history

def expandTokens : List LzToken → List Nat → Option (List Nat)
  | [], history => some history
  | token :: tokens, history => do
      let next ← token.expand history
      expandTokens tokens next

/-- One logical symbol-buffer record `(distance low, distance high, literal or
length-minus-three)`.  Keeping records grouped avoids importing concrete memory
or pointer notions into the semantic layer. -/
abbrev SymbolRecord := Nat × Nat × Nat

def symbolRecordToken (record : SymbolRecord) : Option LzToken := do
  let (low, high, value) := record
  guard (low < 256 ∧ high < 256 ∧ value < 256)
  let distance := low + 256 * high
  if distance = 0 then
    pure (.literal value)
  else do
    guard (distance ≤ 32768)
    pure (.copy (value + 3) distance)

/-- Functional representation relation for the concrete three-byte symbol
buffer.  -/
def SymbolBufferRep (records : List SymbolRecord)
    (tokens : List LzToken) : Prop :=
  records.mapM symbolRecordToken = some tokens

structure BitstreamContinuation where
  bytes : List Nat
  bufferedBits : List Nat
  deriving DecidableEq, Repr

def BitstreamContinuation.bits (continuation : BitstreamContinuation) : List Nat :=
  bitsOfBytes continuation.bytes ++ continuation.bufferedBits

def BitstreamContinuation.Valid (continuation : BitstreamContinuation) : Prop :=
  NatBytes continuation.bytes ∧
    (∀ bit ∈ continuation.bufferedBits, bit ≤ 1) ∧
    continuation.bufferedBits.length ≤ 15

inductive BlockKind where
  | stored
  | fixed
  | dynamic
  deriving DecidableEq, Repr

def BlockKind.code : BlockKind → Nat
  | .stored => 0
  | .fixed => 1
  | .dynamic => 2

/-- Decode just the payload of one block, after its three header bits. -/
def decodePayload : BlockKind → Reader → List Nat → Option (List Nat × Reader)
  | .stored, reader, history => decodeStored reader history
  | .fixed, reader, history =>
      decodeCompressed fixedLiteralLengths fixedDistanceLengths
        (reader.bits.length + 1) reader history
  | .dynamic, reader, history => do
      let (literal, distance, afterTrees) ← readDynamicTrees reader
      decodeCompressed literal distance (afterTrees.bits.length + 1)
        afterTrees history

/-- One independently checkable block step.  Header and payload decoding are
stated against the immutable complete bit stream.  -/
structure EmitsBlock (kind : BlockKind) (final : Bool)
    (stream : List Nat) (start : Nat) (history next : List Nat)
    (finish : Nat) where
  afterFinal : Reader
  afterType : Reader
  readFinal : Reader.readBits 1 { bits := stream, pos := start } =
    some (if final then 1 else 0, afterFinal)
  readType : afterFinal.readBits 2 = some (kind.code, afterType)
  payload : decodePayload kind afterType history =
    some (next, { bits := stream, pos := finish })
  tokens : List LzToken
  tokensValid : ∀ token ∈ tokens, token.Valid
  expands : expandTokens tokens history = some next

/-- A sequence of zero or more blocks, starting at `start` with `history` and
ending at `finish` with `output`.  An open history ends in `empty`; a terminal
history ends in exactly one final block. -/
inductive DeflateSemanticTrace.ProducerHistory (stream : List Nat) :
    Nat → List Nat → Nat → List Nat → Nat → Bool → Prop where
  | empty (position : Nat) (history : List Nat) :
      ProducerHistory stream position history position history 0 false
  | final {kind : BlockKind} {start finish : Nat} {history output : List Nat}
      (block : EmitsBlock kind true stream start history output finish) :
      ProducerHistory stream start history finish output 1 true
  | next {kind : BlockKind} {start middle finish : Nat}
      {history intermediate output : List Nat} {blocks : Nat} {terminal : Bool}
      (block : EmitsBlock kind false stream start history intermediate middle)
      (tail : ProducerHistory stream middle intermediate finish output blocks terminal) :
      ProducerHistory stream start history finish output (blocks + 1) terminal

/-- Bytes emitted to the caller since stream initialization. -/
def publicOutput (state : Globals) (strm : Int) : List Int :=
  region state (DeflateSlow.outputBase state strm)
    (PutByte.cell state (strm + ZStream.totalOut))

/-- Bytes read from the caller since stream initialization. -/
def consumedInput (state : Globals) (strm : Int) : List Int :=
  region state (DeflateSlow.inputBase state strm)
    (PutByte.cell state (strm + ZStream.totalIn))

/-- Complete bytes emitted by the producer but not necessarily copied to the
caller's current output slice yet. -/
def pendingOutput (state : Globals) (statePtr : Int) : List Int :=
  region state (PutByte.cell state (statePtr + DeflateState.pendingOut))
    (PutByte.cell state (statePtr + DeflateState.pending))

/-- The complete byte prefix produced so far.  `flush_pending` only moves the
boundary between the two lists, so this representation is stable across a
partial public-output copy. -/
def logicalOutput (state : Globals) (strm : Int) : List Int :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  publicOutput state strm ++ pendingOutput state statePtr

/-- Low-first bits retained in `bi_buf`. -/
def lowBits : Nat → Nat → List Nat
  | _, 0 => []
  | value, width + 1 => value % 2 :: lowBits (value / 2) width

/-- Raw DEFLATE continuation represented by the concrete output state.  The
first two complete bytes are the zlib wrapper header.  A terminal state may
also contain the four trailer bytes; the trace cursor stops before them. -/
def continuation (state : Globals) (strm : Int) :
    LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.BitstreamContinuation :=
  let statePtr := PutByte.cell state (strm + ZStream.state)
  { bytes := LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.intsToNats
      ((logicalOutput state strm).drop 2)
    bufferedBits := lowBits
      (BV.norm 16 (PutByte.cell state (statePtr + DeflateState.biBuf))).toNat
      (BV.norm 32 (PutByte.cell state (statePtr + DeflateState.biValid))).toNat }

/-- The concrete three-byte record read later by the fixed and dynamic block
emitters. -/
def recordAt (state : Globals) (statePtr : Int) (index : Nat) :
    IntermediateSpecs.DeflateSlow.SymbolRecord :=
  let offset := 3 * Int.ofNat index
  let distance := CompressDynamicBlock.symbolDistance state statePtr offset
  let literal := CompressDynamicBlock.symbolLiteral state statePtr offset
  (distance.toNat % 256, distance.toNat / 256, literal.toNat)

/-- A ghost list describes exactly the live prefix of the concrete symbol
buffer.  The byte cursor is included so the next `_tr_tally` call appends at
the list boundary. -/
structure SymbolBufferContents (state : Globals) (statePtr : Int)
    (records : List IntermediateSpecs.DeflateSlow.SymbolRecord) : Prop where
  cursor : PutByte.cell state (statePtr + DeflateState.symNext) =
    3 * Int.ofNat records.length
  recordsAt : ∀ index (bound : index < records.length),
    recordAt state statePtr index = records[index]

/-- A concrete buffer whose records decode to a neutral token list. -/
def BufferedTokens (state : Globals) (statePtr : Int)
    (tokens : List IntermediateSpecs.DeflateSlow.LzToken) : Prop :=
  ∃ records, SymbolBufferContents state statePtr records ∧
    IntermediateSpecs.DeflateSlow.SymbolBufferRep records tokens

end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end
