-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Heatshrink.Code
import LHL.Bench.Clib.Heatshrink.IntermediateSpecs.Models.Common

/-!
# The decoder as a pure state machine

`Dec` is the 296-cell `heatshrink_decoder` block read field by field
(`Code/Layout.lean`); `decOf` reads it out of memory, `putDec` writes one back.
Each decoder function has an exact functional model below, mirroring the
transcription statement by statement, with its `BitVec` operations
(`BV.binaryTotal`, `BV.norm`) left as they are: What the models mean (bits consumed, bytes produced) is the
business of `DecoderInv.lean`.

The models assume `DecWf`, the shape every reachable decoder has: in range
fields, an input index inside the input buffer, a single-bit `bit_index`, and a
state among the five the 8/4 configuration reaches (`BACKREF_INDEX_MSB` and
`BACKREF_COUNT_MSB` need more than 8 window or lookahead bits).

A function that writes the output buffer returns the bytes it pushed; its
memory effect is the block written back, then those bytes emitted through the
counter (`emitBytes`), whatever the order of the stores in the code.
-/

namespace LHL.Bench.Clib.Heatshrink.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Heatshrink.TCB
/-- The fields of `heatshrink_decoder`, in layout order, then its two arrays:
the 32-byte input buffer and the 256-byte window. -/
structure Dec where
  inputSize : Int
  inputIndex : Int
  outputCount : Int
  outputIndex : Int
  headIndex : Int
  state : Int
  currentByte : Int
  bitIndex : Int
  input : List Int
  window : List Int
  deriving Repr, DecidableEq

namespace Dec

/-- The block's cells, in `Decoder.*` offset order. -/
def cells (d : Dec) : List Int :=
  [d.inputSize, d.inputIndex, d.outputCount, d.outputIndex, d.headIndex, d.state,
    d.currentByte, d.bitIndex] ++ d.input ++ d.window

def ofCells (cells : List Int) : Dec where
  inputSize := cells.getD 0 0
  inputIndex := cells.getD 1 0
  outputCount := cells.getD 2 0
  outputIndex := cells.getD 3 0
  headIndex := cells.getD 4 0
  state := cells.getD 5 0
  currentByte := cells.getD 6 0
  bitIndex := cells.getD 7 0
  input := (cells.drop 8).take 32
  window := (cells.drop 40).take 256

/-- All zero: what `heatshrink_decoder_reset` leaves. -/
def zero : Dec :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, List.replicate 32 0, List.replicate 256 0⟩

end Dec

/-- The decoder block at `hsd`. -/
def decOf (state : Globals) (hsd : Int) : Dec :=
  Dec.ofCells (region state hsd Decoder.size)

/-- Memory with the decoder block at `hsd` replaced by `d`. -/
def putDecMem (contents : List Int) (hsd : Int) (d : Dec) : List Int :=
  writeBlock contents hsd d.cells

def putDec (state : Globals) (hsd : Int) (d : Dec) : Globals :=
  withMemory state (putDecMem (memory state) hsd d)

/-- The block lies in memory, past the null cell. -/
def DecoderBlock (state : Globals) (hsd : Int) : Prop :=
  1 ≤ hsd ∧ RegionValid state hsd Decoder.size

/-- A `bit_index` of the decoder: 0 (no bit left in `current_byte`) or a single
bit. -/
def DecBitIndex (bitIndex : Int) : Prop :=
  bitIndex = 0 ∨ ∃ shift : Nat, shift < 8 ∧ bitIndex = 2 ^ shift

/-- The shape of every reachable decoder. -/
def DecWf (d : Dec) : Prop :=
  d.input.length = 32 ∧ d.window.length = 256 ∧
    ByteString d.input ∧ ByteString d.window ∧
    0 ≤ d.inputSize ∧ d.inputSize ≤ 32 ∧
    (d.inputSize = 0 → d.inputIndex = 0) ∧
    (d.inputSize ≠ 0 → 0 ≤ d.inputIndex ∧ d.inputIndex < d.inputSize) ∧
    0 ≤ d.currentByte ∧ d.currentByte < 256 ∧ DecBitIndex d.bitIndex ∧
    0 ≤ d.headIndex ∧ d.headIndex < 65536 ∧
    0 ≤ d.outputIndex ∧ d.outputIndex < 65536 ∧
    0 ≤ d.outputCount ∧ d.outputCount < 65536 ∧
    (d.state = Decoder.TAG_BIT ∨ d.state = Decoder.YIELD_LITERAL ∨
      d.state = Decoder.BACKREF_INDEX_LSB ∨ d.state = Decoder.BACKREF_COUNT_LSB ∨
      d.state = Decoder.YIELD_BACKREF)

/-! ## `get_bits` (decoder.c:290-335) -/

namespace DecoderModel

/-- Pull the next input byte into `current_byte`. -/
def loadByte (d : Dec) : Dec :=
  let byte := BV.norm 8 (d.input.getD d.inputIndex.toNat 0)
  let index := BV.binaryTotal 16 .add d.inputIndex 1
  let loaded := { d with currentByte := byte, inputIndex := index }
  let emptied :=
    if index = d.inputSize then { loaded with inputIndex := 0, inputSize := 0 } else loaded
  { emptied with bitIndex := 128 }

/-- The result and the
decoder, the result `NO_BITS` when the input ran out on the way. -/
def getBitsLoop : Nat → Int → Dec → Int × Dec
  | 0, acc, d => (acc, d)
  | count + 1, acc, d =>
      if d.bitIndex = 0 ∧ d.inputSize = 0 then (NO_BITS, d)
      else
        let d := if d.bitIndex = 0 then loadByte d else d
        let shifted := BV.binaryTotal 16 .shl acc 1
        let acc :=
          if BV.binaryTotal 8 .and d.currentByte d.bitIndex ≠ 0 then
            BV.binaryTotal 16 .or shifted 1
          else shifted
        getBitsLoop count acc { d with bitIndex := BV.binaryTotal 8 .lshr d.bitIndex 1 }

/-- `get_bits(hsd, count)`: the result and the decoder after. -/
def getBits (d : Dec) (count : Int) : Int × Dec :=
  if 15 < count then (NO_BITS, d)
  else if d.inputSize = 0 ∧ d.bitIndex < BV.binaryTotal 32 .shl 1 (count - 1) then (NO_BITS, d)
  else getBitsLoop count.toNat 0 d

/-! ## The states (decoder.c:186-286) -/

/-- `st_tag_bit`: the next state and the decoder. -/
def stTagBit (d : Dec) : Int × Dec :=
  let (bits, d) := getBits d 1
  if bits = NO_BITS then (Decoder.TAG_BIT, d)
  else if bits ≠ 0 then (Decoder.YIELD_LITERAL, d)
  else (Decoder.BACKREF_INDEX_LSB, { d with outputIndex := 0 })

/-- `st_yield_literal`, `count` bytes already in a buffer of `bufSize`: the next
state, the decoder, the bytes pushed. -/
def stYieldLiteral (d : Dec) (count bufSize : Int) : Int × Dec × List Int :=
  if BV.relation 64 .ult count bufSize then
    let (byte, d) := getBits d 8
    if byte = NO_BITS then (Decoder.YIELD_LITERAL, d, [])
    else
      let c := BV.norm 8 (BV.binaryTotal 16 .and byte 0xFF)
      let slot := BV.binaryTotal 32 .and d.headIndex 255
      let d := { d with headIndex := BV.binaryTotal 16 .add d.headIndex 1 }
      (Decoder.TAG_BIT, { d with window := d.window.set slot.toNat c }, [c])
  else (Decoder.YIELD_LITERAL, d, [])

/-- `st_backref_index_lsb`. -/
def stBackrefIndexLsb (d : Dec) : Int × Dec :=
  let (bits, d) := getBits d 8
  if bits = NO_BITS then (Decoder.BACKREF_INDEX_LSB, d)
  else
    let index := BV.binaryTotal 16 .add (BV.binaryTotal 16 .or d.outputIndex bits) 1
    (Decoder.BACKREF_COUNT_LSB, { d with outputIndex := index, outputCount := 0 })

/-- `st_backref_count_lsb`. -/
def stBackrefCountLsb (d : Dec) : Int × Dec :=
  let (bits, d) := getBits d 4
  if bits = NO_BITS then (Decoder.BACKREF_COUNT_LSB, d)
  else
    (Decoder.YIELD_BACKREF,
      { d with outputCount := BV.binaryTotal 16 .add (BV.binaryTotal 16 .or d.outputCount bits) 1 })

/-- The decoder and the bytes
pushed so far. -/
def backrefLoop : Nat → Dec → List Int → Dec × List Int
  | 0, d, pushed => (d, pushed)
  | count + 1, d, pushed =>
      let from_ := BV.binaryTotal 32 .and (BV.binaryTotal 32 .sub d.headIndex d.outputIndex) 255
      let c := BV.norm 8 (d.window.getD from_.toNat 0)
      let to := BV.binaryTotal 32 .and d.headIndex 255
      backrefLoop count
        { d with window := d.window.set to.toNat c,
                 headIndex := BV.binaryTotal 16 .add d.headIndex 1 }
        (pushed ++ [c])

/-- `st_yield_backref`, `count` bytes already in a buffer of `bufSize`. -/
def stYieldBackref (d : Dec) (count bufSize : Int) : Int × Dec × List Int :=
  let room := BV.binaryTotal 64 .sub bufSize count
  if BV.relation 64 .ult 0 room then
    let n := if BV.relation 64 .ult d.outputCount room then d.outputCount else room
    let (d, pushed) := backrefLoop n.toNat d []
    let d := { d with outputCount := BV.binaryTotal 16 .sub d.outputCount n }
    if d.outputCount = 0 then (Decoder.TAG_BIT, d, pushed) else (Decoder.YIELD_BACKREF, d, pushed)
  else (Decoder.YIELD_BACKREF, d, [])

/-- The state function of `d.state`, with `count` bytes already pushed
in this poll. `none` for a state the configuration does not reach. -/
def decStep (d : Dec) (count bufSize : Int) : Option (Int × Dec × List Int) :=
  if d.state = Decoder.TAG_BIT then
    some ((stTagBit d).1, (stTagBit d).2, [])
  else if d.state = Decoder.YIELD_LITERAL then some (stYieldLiteral d count bufSize)
  else if d.state = Decoder.BACKREF_INDEX_LSB then
    some ((stBackrefIndexLsb d).1, (stBackrefIndexLsb d).2, [])
  else if d.state = Decoder.BACKREF_COUNT_LSB then
    some ((stBackrefCountLsb d).1, (stBackrefCountLsb d).2, [])
  else if d.state = Decoder.YIELD_BACKREF then some (stYieldBackref d count bufSize)
  else none

/-- A pass stores the next state; -/
inductive DecRun (bufSize : Int) : Dec → List Int → Dec → List Int → Int → Prop
  | stop {d : Dec} {pushed : List Int} {next : Int} {d1 : Dec} {bytes : List Int} :
      decStep d pushed.length bufSize = some (next, d1, bytes) →
      BV.norm 8 next = d.state →
      DecRun bufSize d pushed { d1 with state := BV.norm 8 next } (pushed ++ bytes)
        (if ((pushed ++ bytes).length : Int) = bufSize then Decoder.POLL_MORE
          else Decoder.POLL_EMPTY)
  | step {d : Dec} {pushed : List Int} {next : Int} {d1 : Dec} {bytes : List Int}
      {final : Dec} {finalPushed : List Int} {result : Int} :
      decStep d pushed.length bufSize = some (next, d1, bytes) →
      BV.norm 8 next ≠ d.state →
      DecRun bufSize { d1 with state := BV.norm 8 next } (pushed ++ bytes)
        final finalPushed result →
      DecRun bufSize d pushed final finalPushed result

/-! ## Entry points (decoder.c:80-114, 337-361) -/

/-- `heatshrink_decoder_sink` with `size` bytes `source` offered (`source` is
the region read from `in_buf`, at least as long as what is taken): the result,
the decoder, the count stored through `input_size`. -/
def sink (d : Dec) (source : List Int) (size : Int) : Int × Dec × Int :=
  let rem := BV.binaryTotal 64 .sub 32 d.inputSize
  if BV.relation 64 .eq rem 0 then (Decoder.SINK_FULL, d, 0)
  else
    let n := if BV.relation 64 .ult rem size then rem else size
    let taken := (source.take n.toNat).map (BV.norm 8)
    (Decoder.SINK_OK,
      { d with input := writeBlock d.input d.inputSize taken,
               inputSize := BV.binaryTotal 16 .add d.inputSize n },
      n)

/-- `heatshrink_decoder_finish`'s result. -/
def finish (d : Dec) : Int :=
  if d.state = Decoder.TAG_BIT ∨ d.state = Decoder.BACKREF_INDEX_LSB ∨
      d.state = Decoder.BACKREF_INDEX_MSB ∨ d.state = Decoder.BACKREF_COUNT_LSB ∨
      d.state = Decoder.BACKREF_COUNT_MSB ∨ d.state = Decoder.YIELD_LITERAL then
    if d.inputSize = 0 then Decoder.FINISH_DONE else Decoder.FINISH_MORE
  else Decoder.FINISH_MORE

end DecoderModel

end LHL.Bench.Clib.Heatshrink.IntermediateSpecs
