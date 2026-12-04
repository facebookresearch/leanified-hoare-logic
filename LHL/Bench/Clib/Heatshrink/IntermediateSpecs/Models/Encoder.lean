-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Heatshrink.Code
import LHL.Bench.Clib.Heatshrink.IntermediateSpecs.Models.Common

/-!
# The encoder as a pure state machine

`Enc` is the 1035-cell `heatshrink_encoder` block read field by field
(`Code/Layout.lean`): ten scalars, the unused `search_index.size`, the 512
cells of the index, the 512-byte buffer (backlog, then input). `encOf` reads it
out of memory, `putEnc` writes one back. Each encoder function has an exact
functional model below that mirrors the transcription statement by statement,
`BitVec` operations included, with one exception: `find_longest_match` is not
modelled, and `st_step_search` takes the match it reports as a parameter, any
match its contract allows (`MatchFound`). The encoder is therefore modelled as
a relation (`EncAdvance`, `EncRun`), which is all the round trip needs: any
valid match decodes back to the input.

The models assume `EncWf`, the shape of every reachable encoder. What they
mean (bits emitted, input encoded) is the business of `EncoderInv.lean`.
-/

namespace LHL.Bench.Clib.Heatshrink.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Heatshrink.TCB
/-- The fields of `heatshrink_encoder` in layout order, the unused
`search_index.size`, the index, the buffer. -/
structure Enc where
  inputSize : Int
  matchScanIndex : Int
  matchLength : Int
  matchPos : Int
  outgoingBits : Int
  outgoingBitsCount : Int
  flags : Int
  state : Int
  currentByte : Int
  bitIndex : Int
  indexSize : Int
  index : List Int
  buffer : List Int
  deriving Repr, DecidableEq

namespace Enc

/-- The block's cells, in `Encoder.*` offset order. -/
def cells (e : Enc) : List Int :=
  [e.inputSize, e.matchScanIndex, e.matchLength, e.matchPos, e.outgoingBits,
    e.outgoingBitsCount, e.flags, e.state, e.currentByte, e.bitIndex, e.indexSize] ++
    e.index ++ e.buffer

def ofCells (cells : List Int) : Enc where
  inputSize := cells.getD 0 0
  matchScanIndex := cells.getD 1 0
  matchLength := cells.getD 2 0
  matchPos := cells.getD 3 0
  outgoingBits := cells.getD 4 0
  outgoingBitsCount := cells.getD 5 0
  flags := cells.getD 6 0
  state := cells.getD 7 0
  currentByte := cells.getD 8 0
  bitIndex := cells.getD 9 0
  indexSize := cells.getD 10 0
  index := (cells.drop 11).take 512
  buffer := (cells.drop 523).take 512

end Enc

/-- The encoder block at `hse`. -/
def encOf (state : Globals) (hse : Int) : Enc :=
  Enc.ofCells (region state hse Encoder.size)

/-- Memory with the encoder block at `hse` replaced by `e`. -/
def putEncMem (contents : List Int) (hse : Int) (e : Enc) : List Int :=
  writeBlock contents hse e.cells

def putEnc (state : Globals) (hse : Int) (e : Enc) : Globals :=
  withMemory state (putEncMem (memory state) hse e)

/-- The block lies in memory, past the null cell. -/
def EncoderBlock (state : Globals) (hse : Int) : Prop :=
  1 ≤ hse ∧ RegionValid state hse Encoder.size

/-- A `bit_index` of the encoder: a single bit (it is reset to `0x80` as soon
as it reaches 0). -/
def EncBitIndex (bitIndex : Int) : Prop :=
  ∃ shift : Nat, shift < 8 ∧ bitIndex = 2 ^ shift

/-- `do_indexing`'s index, read as a chain: every position below the end of the
input points to an earlier position holding the same byte, or ends the chain
(`0xFFFF`, `-1` as an `int16_t`). -/
def IndexSound (e : Enc) : Prop :=
  ∀ position : Nat, (position : Int) < 256 + e.inputSize →
    e.index.getD position 0 = 0xFFFF ∨
      (0 ≤ e.index.getD position 0 ∧ e.index.getD position 0 < position ∧
        e.buffer.getD (e.index.getD position 0).toNat 0 = e.buffer.getD position 0)

/-- The shape of every reachable encoder. `match_pos`, `search_index.size` and
the index are not constrained outside the search states: `reset` leaves them
as they were. -/
def EncWf (e : Enc) : Prop :=
  e.index.length = 512 ∧ e.buffer.length = 512 ∧ ByteString e.buffer ∧
    0 ≤ e.inputSize ∧ e.inputSize ≤ 256 ∧
    0 ≤ e.matchScanIndex ∧ 0 ≤ e.matchLength ∧ e.matchLength ≤ 16 ∧
    e.matchScanIndex + e.matchLength ≤ e.inputSize ∧
    0 ≤ e.outgoingBits ∧ e.outgoingBits < 65536 ∧
    0 ≤ e.outgoingBitsCount ∧ e.outgoingBitsCount ≤ 8 ∧
    (e.flags = 0 ∨ e.flags = 1) ∧ 0 ≤ e.state ∧ e.state ≤ 9 ∧
    0 ≤ e.currentByte ∧ e.currentByte < 256 ∧ EncBitIndex e.bitIndex ∧
    e.currentByte % (2 * e.bitIndex) = 0 ∧
    (Encoder.SEARCH ≤ e.state ∧ e.state ≤ Encoder.YIELD_BR_LENGTH → IndexSound e)

namespace EncoderModel

/-! ## Bits out (encoder.c:528-584) -/

/-- Current byte, bit index, bytes pushed. -/
def pushBitsLoop (bits : Int) : Nat → Int → Int → List Int → Int × Int × List Int
  | 0, current, bitIndex, pushed => (current, bitIndex, pushed)
  | i + 1, current, bitIndex, pushed =>
      let current :=
        if BV.binaryTotal 32 .and bits (BV.binaryTotal 32 .shl 1 i) ≠ 0 then
          BV.binaryTotal 8 .or current bitIndex
        else current
      let bitIndex := BV.binaryTotal 8 .lshr bitIndex 1
      if bitIndex = 0 then pushBitsLoop bits i 0 128 (pushed ++ [current])
      else pushBitsLoop bits i current bitIndex pushed

/-- `push_bits(hse, count, bits, oi)`: the encoder and the bytes pushed. -/
def pushBits (e : Enc) (count bits : Int) : Enc × List Int :=
  if count = 8 ∧ e.bitIndex = 0x80 then (e, [bits])
  else
    let (current, bitIndex, pushed) := pushBitsLoop bits count.toNat e.currentByte e.bitIndex []
    ({ e with currentByte := current, bitIndex := bitIndex }, pushed)

/-- `push_outgoing_bits`: the count returned, the encoder, the bytes pushed. -/
def pushOutgoingBits (e : Enc) : Int × Enc × List Int :=
  let count := if 8 < e.outgoingBitsCount then 8 else e.outgoingBitsCount
  let bits :=
    if 8 < e.outgoingBitsCount then
      BV.norm 8 (BV.binaryTotal 32 .lshr e.outgoingBits (e.outgoingBitsCount - 8))
    else BV.norm 8 e.outgoingBits
  if 0 < count then
    let (e, pushed) := pushBits e count bits
    (count, { e with outgoingBitsCount := BV.binaryTotal 8 .sub e.outgoingBitsCount count }, pushed)
  else (count, e, [])

/-- `push_literal_byte`: the byte at `match_scan_index - 1` of the input. -/
def pushLiteralByte (e : Enc) : Enc × List Int :=
  let processed := BV.binaryTotal 16 .sub e.matchScanIndex 1
  let offset := BV.binaryTotal 16 .add 256 processed
  pushBits e 8 (BV.norm 8 (e.buffer.getD offset.toNat 0))

/-! ## Buffer management (encoder.c:402-439, 586-604) -/

/-- What `do_indexing` stores at `index[position]`: the last earlier position
holding the same byte, `0xFFFF` if none. -/
def prevOccurrence (buffer : List Int) (position : Nat) : Int :=
  let byte := BV.norm 8 (buffer.getD position 0)
  match (List.range position).reverse.find? (fun j => BV.norm 8 (buffer.getD j 0) = byte) with
  | some j => Int.ofNat j
  | none => 0xFFFF

/-- `do_indexing`: the index of the backlog and the input. -/
def doIndexing (e : Enc) : Enc :=
  let indexEnd := BV.binaryTotal 16 .add 256 e.inputSize
  { e with index :=
      writeBlock e.index 0 ((List.range indexEnd.toNat).map (prevOccurrence e.buffer)) }

/-- `save_backlog`: the 256 bytes before the unprocessed input become the
backlog, the unprocessed input moves to the start of the input area. -/
def saveBacklog (e : Enc) : Enc :=
  let rem := BV.binaryTotal 16 .sub 256 e.matchScanIndex
  let shift := BV.binaryTotal 16 .add 256 rem
  let from_ := BV.binaryTotal 64 .sub 256 rem
  { e with
    buffer := writeBlock e.buffer 0
      (((e.buffer.drop from_.toNat).take shift.toNat).map (BV.norm 8)),
    matchScanIndex := 0,
    inputSize := BV.binaryTotal 16 .sub e.inputSize from_ }

/-! ## The states (encoder.c:260-381) -/

/-- `st_step_search`'s `end`: the position of the next byte to encode. -/
def searchEnd (e : Enc) : Int := BV.binaryTotal 16 .add 256 e.matchScanIndex

/-- `st_step_search`'s `max_possible`. -/
def searchMaxLength (e : Enc) : Int :=
  if e.inputSize - e.matchScanIndex < 16 then BV.norm 16 (e.inputSize - e.matchScanIndex)
  else 16

/-- What `find_longest_match` may report for the search of `e`: nothing, or a
distance and a length (at least 2, at most `max_possible`) such that the bytes
from `end` repeat those `distance` back, overlap allowed. -/
def MatchFound (e : Enc) : Option (Int × Int) → Prop
  | none => True
  | some (distance, length) =>
      1 ≤ distance ∧ distance ≤ 256 ∧ 2 ≤ length ∧ length ≤ searchMaxLength e ∧
        ∀ i : Nat, (i : Int) < length →
          BV.norm 8 (e.buffer.getD (searchEnd e - distance + i).toNat 0) =
            BV.norm 8 (e.buffer.getD (searchEnd e + i).toNat 0)

/-- `st_step_search`, with `found` what `find_longest_match` reported (`none`
for `MATCH_NOT_FOUND`): the next state and the encoder. -/
def stStepSearch (e : Enc) (found : Option (Int × Int)) : Int × Enc :=
  let finishing := BV.binaryTotal 8 .and e.flags Encoder.FLAG_IS_FINISHING
  let limit : Int := if finishing ≠ 0 then 1 else 16
  if e.inputSize - limit < e.matchScanIndex then
    (if finishing ≠ 0 then Encoder.FLUSH_BITS else Encoder.SAVE_BACKLOG, e)
  else
    match found with
    | none =>
        (Encoder.YIELD_TAG_BIT,
          { e with matchScanIndex := BV.binaryTotal 16 .add e.matchScanIndex 1, matchLength := 0 })
    | some (distance, length) =>
        (Encoder.YIELD_TAG_BIT, { e with matchPos := distance, matchLength := length })

/-- `st_yield_tag_bit`, `count` bytes already in a buffer of `bufSize`: the next
state, the encoder, the bytes pushed. -/
def stYieldTagBit (e : Enc) (count bufSize : Int) : Int × Enc × List Int :=
  if BV.relation 64 .ult count bufSize then
    if e.matchLength = 0 then
      let (e, pushed) := pushBits e 1 LITERAL_MARKER
      (Encoder.YIELD_LITERAL, e, pushed)
    else
      let (e, pushed) := pushBits e 1 BACKREF_MARKER
      (Encoder.YIELD_BR_INDEX,
        { e with outgoingBits := BV.binaryTotal 16 .sub e.matchPos 1, outgoingBitsCount := 8 },
        pushed)
  else (Encoder.YIELD_TAG_BIT, e, [])

/-- `st_yield_literal`. -/
def stYieldLiteral (e : Enc) (count bufSize : Int) : Int × Enc × List Int :=
  if BV.relation 64 .ult count bufSize then
    let (e, pushed) := pushLiteralByte e
    (Encoder.SEARCH, e, pushed)
  else (Encoder.YIELD_LITERAL, e, [])

/-- `st_yield_br_index`. -/
def stYieldBrIndex (e : Enc) (count bufSize : Int) : Int × Enc × List Int :=
  if BV.relation 64 .ult count bufSize then
    let (sent, e, pushed) := pushOutgoingBits e
    if 0 < sent then (Encoder.YIELD_BR_INDEX, e, pushed)
    else
      (Encoder.YIELD_BR_LENGTH,
        { e with outgoingBits := BV.binaryTotal 16 .sub e.matchLength 1, outgoingBitsCount := 4 },
        pushed)
  else (Encoder.YIELD_BR_INDEX, e, [])

/-- `st_yield_br_length`. -/
def stYieldBrLength (e : Enc) (count bufSize : Int) : Int × Enc × List Int :=
  if BV.relation 64 .ult count bufSize then
    let (sent, e, pushed) := pushOutgoingBits e
    if 0 < sent then (Encoder.YIELD_BR_LENGTH, e, pushed)
    else
      (Encoder.SEARCH,
        { e with matchScanIndex := BV.binaryTotal 16 .add e.matchScanIndex e.matchLength,
                 matchLength := 0 },
        pushed)
  else (Encoder.YIELD_BR_LENGTH, e, [])

/-- `st_flush_bit_buffer`. -/
def stFlushBitBuffer (e : Enc) (count bufSize : Int) : Int × Enc × List Int :=
  if e.bitIndex = 0x80 then (Encoder.DONE, e, [])
  else if BV.relation 64 .ult count bufSize then (Encoder.DONE, e, [e.currentByte])
  else (Encoder.FLUSH_BITS, e, [])

/-- `FILLED` indexes; the other five call their
state function. `count` bytes were already pushed in this poll. -/
inductive EncAdvance (count bufSize : Int) : Enc → Enc → List Int → Prop
  | filled {e : Enc} :
      e.state = Encoder.FILLED →
      EncAdvance count bufSize e { doIndexing e with state := Encoder.SEARCH } []
  | search {e : Enc} {found : Option (Int × Int)} :
      e.state = Encoder.SEARCH → MatchFound e found →
      EncAdvance count bufSize e
        { (stStepSearch e found).2 with state := BV.norm 8 (stStepSearch e found).1 } []
  | yieldTagBit {e : Enc} :
      e.state = Encoder.YIELD_TAG_BIT →
      EncAdvance count bufSize e
        { (stYieldTagBit e count bufSize).2.1 with
          state := BV.norm 8 (stYieldTagBit e count bufSize).1 }
        (stYieldTagBit e count bufSize).2.2
  | yieldLiteral {e : Enc} :
      e.state = Encoder.YIELD_LITERAL →
      EncAdvance count bufSize e
        { (stYieldLiteral e count bufSize).2.1 with
          state := BV.norm 8 (stYieldLiteral e count bufSize).1 }
        (stYieldLiteral e count bufSize).2.2
  | yieldBrIndex {e : Enc} :
      e.state = Encoder.YIELD_BR_INDEX →
      EncAdvance count bufSize e
        { (stYieldBrIndex e count bufSize).2.1 with
          state := BV.norm 8 (stYieldBrIndex e count bufSize).1 }
        (stYieldBrIndex e count bufSize).2.2
  | yieldBrLength {e : Enc} :
      e.state = Encoder.YIELD_BR_LENGTH →
      EncAdvance count bufSize e
        { (stYieldBrLength e count bufSize).2.1 with
          state := BV.norm 8 (stYieldBrLength e count bufSize).1 }
        (stYieldBrLength e count bufSize).2.2
  | saveBacklog {e : Enc} :
      e.state = Encoder.SAVE_BACKLOG →
      EncAdvance count bufSize e { saveBacklog e with state := BV.norm 8 Encoder.NOT_FULL } []

/-- `NOT_FULL` and `DONE` return at once, `FLUSH_BITS` after its state function;
any other pass returns `MORE` when the state did not change and the buffer is
full. -/
inductive EncRun (bufSize : Int) : Enc → List Int → Enc → List Int → Int → Prop
  | notFull {e : Enc} {pushed : List Int} :
      e.state = Encoder.NOT_FULL → EncRun bufSize e pushed e pushed Encoder.POLL_EMPTY
  | done {e : Enc} {pushed : List Int} :
      e.state = Encoder.DONE → EncRun bufSize e pushed e pushed Encoder.POLL_EMPTY
  | flush {e : Enc} {pushed : List Int} :
      e.state = Encoder.FLUSH_BITS →
      EncRun bufSize e pushed
        { (stFlushBitBuffer e pushed.length bufSize).2.1 with
          state := BV.norm 8 (stFlushBitBuffer e pushed.length bufSize).1 }
        (pushed ++ (stFlushBitBuffer e pushed.length bufSize).2.2) Encoder.POLL_EMPTY
  | more {e : Enc} {pushed : List Int} {next : Enc} {bytes : List Int} :
      EncAdvance pushed.length bufSize e next bytes →
      next.state = e.state → ((pushed ++ bytes).length : Int) = bufSize →
      EncRun bufSize e pushed next (pushed ++ bytes) Encoder.POLL_MORE
  | step {e : Enc} {pushed : List Int} {next : Enc} {bytes : List Int}
      {final : Enc} {finalPushed : List Int} {result : Int} :
      EncAdvance pushed.length bufSize e next bytes →
      ¬ (next.state = e.state ∧ ((pushed ++ bytes).length : Int) = bufSize) →
      EncRun bufSize next (pushed ++ bytes) final finalPushed result →
      EncRun bufSize e pushed final finalPushed result

/-! ## Entry points (encoder.c:118-166, 252-258) -/

/-- `heatshrink_encoder_reset`: the buffer zeroed and the scalars reset;
`match_pos`, `search_index.size` and the index keep their contents. -/
def reset (e : Enc) : Enc :=
  { e with inputSize := 0, state := Encoder.NOT_FULL, matchScanIndex := 0, flags := 0,
           bitIndex := 128, currentByte := 0, matchLength := 0, outgoingBits := 0,
           outgoingBitsCount := 0, buffer := List.replicate 512 0 }

/-- `heatshrink_encoder_sink` with `size` bytes `source` offered (`source` is
the region read from `in_buf`, at least as long as what is taken): the result,
the encoder, the count stored through `input_size` (`none` when nothing is
stored). -/
def sink (e : Enc) (source : List Int) (size : Int) : Int × Enc × Option Int :=
  if BV.binaryTotal 8 .and e.flags Encoder.FLAG_IS_FINISHING ≠ 0 then
    (Encoder.SINK_ERROR_MISUSE, e, none)
  else if e.state ≠ Encoder.NOT_FULL then (Encoder.SINK_ERROR_MISUSE, e, none)
  else
    let writeOffset := BV.binaryTotal 16 .add 256 e.inputSize
    let rem := BV.binaryTotal 16 .sub 256 e.inputSize
    let n := if BV.relation 64 .ult rem size then rem else BV.norm 16 size
    let taken := (source.take n.toNat).map (BV.norm 8)
    let e1 := { e with buffer := writeBlock e.buffer writeOffset taken,
                       inputSize := BV.binaryTotal 16 .add e.inputSize n }
    (Encoder.SINK_OK, if n = rem then { e1 with state := Encoder.FILLED } else e1, some n)

/-- `heatshrink_encoder_finish`: the result and the encoder. -/
def finish (e : Enc) : Int × Enc :=
  let e1 := { e with flags := BV.binaryTotal 8 .or e.flags Encoder.FLAG_IS_FINISHING }
  let e2 := if e1.state = Encoder.NOT_FULL then { e1 with state := Encoder.FILLED } else e1
  (if e2.state = Encoder.DONE then Encoder.FINISH_DONE else Encoder.FINISH_MORE, e2)

end EncoderModel

end LHL.Bench.Clib.Heatshrink.IntermediateSpecs
