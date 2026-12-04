-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Heatshrink.Code
import LHL.Bench.Clib.Heatshrink.IntermediateSpecs.Models.Decoder

/-!
# Contracts of the decoder's functions

Every contract is exact: the result and the final state are the model's
(`Models/Decoder.lean`), the decoder block written back with `putDec` and the
bytes pushed emitted through the counter. Preconditions ask for a well-formed
decoder block (`DecWf`) and, for the functions that write the output, an
`OutputArea` apart from the block with the counter at most the buffer size.

`decoder_st_backref_index_msb` and `decoder_st_backref_count_msb` have no
contract: with 8 window bits and 4 lookahead bits no state leads to them, and
the poll's precondition (`DecWf`) excludes their states.
-/

namespace LHL.Bench.Clib.Heatshrink.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs.DecoderModel
/-- The decoder block at `hsd` is in memory and well formed. -/
def DecoderReady (state : Globals) (hsd : Int) : Prop :=
  DecoderBlock state hsd ∧ DecWf (decOf state hsd)

/-- `DecoderReady`, and an output area apart from the block whose counter is at
most the buffer size. -/
def DecoderOutputReady (state : Globals) (hsd buf bufSize outputSize : Int) : Prop :=
  DecoderReady state hsd ∧ OutputArea state hsd Decoder.size buf bufSize outputSize ∧
    0 ≤ cell state outputSize ∧ cell state outputSize ≤ bufSize

/-- The memory after a decoder function that leaves the block `d` and pushed
`bytes`. -/
def decoderOutputMemory (state : Globals) (hsd : Int) (d : Dec) (buf outputSize : Int)
    (bytes : List Int) : List Int :=
  emitBytes (putDecMem (memory state) hsd d) buf outputSize bytes

namespace DecoderReset

/-- decoder.c:80-92: the whole block zeroed. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [hsd] => DecoderBlock state hsd
    | _ => False
  post := fun args state final =>
    match args with
    | [hsd] => final = putDec state hsd Dec.zero
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end DecoderReset

namespace DecoderSink

/-- decoder.c:95-114. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hsd, inBuf, size, inputSize] =>
        DecoderReady state hsd ∧ 1 ≤ inBuf ∧ 1 ≤ inputSize ∧ FitsSize size ∧
          RegionValid state inBuf size ∧ RegionValid state inputSize 1 ∧
          PairwiseDisjoint [(hsd, Decoder.size), (inBuf, size), (inputSize, 1)]
    | _ => False
  post := fun args state result final =>
    match args with
    | [hsd, inBuf, size, inputSize] =>
        let step := sink (decOf state hsd) (region state inBuf size) size
        result = step.1 ∧
          final = withMemory state
            ((putDecMem (memory state) hsd step.2.1).set inputSize.toNat step.2.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecoderSink

namespace DecoderGetBits

/-- decoder.c:290-335. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hsd, _] => DecoderReady state hsd
    | _ => False
  post := fun args state result final =>
    match args with
    | [hsd, count] =>
        result = (getBits (decOf state hsd) count).1 ∧
          final = putDec state hsd (getBits (decOf state hsd) count).2
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecoderGetBits

namespace DecoderPushByte

/-- decoder.c:363-367: `oi->buf[(*oi->output_size)++] = byte`. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [_, buf, _, outputSize, _] =>
        RegionValid state outputSize 1 ∧ 0 ≤ cell state outputSize ∧
          RegionValid state (buf + cell state outputSize) 1
    | _ => False
  post := fun args state final =>
    match args with
    | [_, buf, _, outputSize, byte] =>
        final = withMemory state (emitByte (memory state) buf outputSize byte)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end DecoderPushByte

namespace DecoderStTagBit

/-- decoder.c:186-198. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hsd] => DecoderReady state hsd
    | _ => False
  post := fun args state result final =>
    match args with
    | [hsd] =>
        result = (stTagBit (decOf state hsd)).1 ∧
          final = putDec state hsd (stTagBit (decOf state hsd)).2
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecoderStTagBit

namespace DecoderStYieldLiteral

/-- decoder.c:200-218. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hsd, buf, bufSize, outputSize] => DecoderOutputReady state hsd buf bufSize outputSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [hsd, buf, bufSize, outputSize] =>
        let step := stYieldLiteral (decOf state hsd) (cell state outputSize) bufSize
        result = step.1 ∧
          final = withMemory state (decoderOutputMemory state hsd step.2.1 buf outputSize step.2.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecoderStYieldLiteral

namespace DecoderStBackrefIndexLsb

/-- decoder.c:230-240. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hsd] => DecoderReady state hsd
    | _ => False
  post := fun args state result final =>
    match args with
    | [hsd] =>
        result = (stBackrefIndexLsb (decOf state hsd)).1 ∧
          final = putDec state hsd (stBackrefIndexLsb (decOf state hsd)).2
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecoderStBackrefIndexLsb

namespace DecoderStBackrefCountLsb

/-- decoder.c:252-260. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hsd] => DecoderReady state hsd
    | _ => False
  post := fun args state result final =>
    match args with
    | [hsd] =>
        result = (stBackrefCountLsb (decOf state hsd)).1 ∧
          final = putDec state hsd (stBackrefCountLsb (decOf state hsd)).2
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecoderStBackrefCountLsb

namespace DecoderStYieldBackref

/-- decoder.c:262-286. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hsd, buf, bufSize, outputSize] => DecoderOutputReady state hsd buf bufSize outputSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [hsd, buf, bufSize, outputSize] =>
        let step := stYieldBackref (decOf state hsd) (cell state outputSize) bufSize
        result = step.1 ∧
          final = withMemory state (decoderOutputMemory state hsd step.2.1 buf outputSize step.2.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecoderStYieldBackref

namespace DecoderPoll

/-- decoder.c:135-184: -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hsd, outBuf, outBufSize, outputSize] =>
        DecoderReady state hsd ∧ 1 ≤ outBuf ∧ 1 ≤ outputSize ∧
          OutputArea state hsd Decoder.size outBuf outBufSize outputSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [hsd, outBuf, outBufSize, outputSize] =>
        ∃ (d : Dec) (bytes : List Int),
          DecRun outBufSize (decOf state hsd) [] d bytes result ∧
            final = withMemory state
              (emitBytes ((putDecMem (memory state) hsd d).set outputSize.toNat 0)
                outBuf outputSize bytes)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecoderPoll

namespace DecoderFinish

/-- decoder.c:337-361. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hsd] => DecoderBlock state hsd
    | _ => False
  post := fun args state result final =>
    match args with
    | [hsd] => result = finish (decOf state hsd) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecoderFinish

end LHL.Bench.Clib.Heatshrink.IntermediateSpecs
