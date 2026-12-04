-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Heatshrink.Code
import LHL.Bench.Clib.Heatshrink.IntermediateSpecs.Models.Encoder

/-!
# Contracts of the encoder's functions

As for the decoder: the result and the final state are the model's
(`Models/Encoder.lean`), the block written back with `putEnc`, the bytes pushed
emitted through the counter. Three functions use the arena for a stack object
(`do_indexing`'s `last`, `st_step_search`'s `match_length`, and the poll that
calls them): their final memory agrees with the model's below `heap_top` only,
and their precondition asks for the room and for the caller's data below
`heap_top`. `find_longest_match` and the functions above it are relations: any
match `MatchFound` allows.
-/

namespace LHL.Bench.Clib.Heatshrink.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Heatshrink.TCB
open LHL.Bench.Clib.Heatshrink.IntermediateSpecs.EncoderModel
/-- The encoder block at `hse` is in memory and well formed. -/
def EncoderReady (state : Globals) (hse : Int) : Prop :=
  EncoderBlock state hse ∧ EncWf (encOf state hse)

/-- `EncoderReady`, and an output area apart from the block whose counter is
below the buffer size: room for the one byte a push can emit. -/
def EncoderPushReady (state : Globals) (hse buf bufSize outputSize : Int) : Prop :=
  EncoderReady state hse ∧ OutputArea state hse Encoder.size buf bufSize outputSize ∧
    0 ≤ cell state outputSize ∧ cell state outputSize < bufSize

/-- `EncoderReady`, and an output area apart from the block whose counter is at
most the buffer size (a state function checks the room itself). -/
def EncoderOutputReady (state : Globals) (hse buf bufSize outputSize : Int) : Prop :=
  EncoderReady state hse ∧ OutputArea state hse Encoder.size buf bufSize outputSize ∧
    0 ≤ cell state outputSize ∧ cell state outputSize ≤ bufSize

/-- The block at `hse` lies below `heap_top`, and the arena has room for
`cells`. -/
def EncoderArena (state : Globals) (hse cells : Int) : Prop :=
  ArenaRoom state cells ∧ hse + Encoder.size ≤ state.vars "heap_top"

/-- The memory after an encoder function that leaves the block `e` and pushed
`bytes`. -/
def encoderOutputMemory (state : Globals) (hse : Int) (e : Enc) (buf outputSize : Int)
    (bytes : List Int) : List Int :=
  emitBytes (putEncMem (memory state) hse e) buf outputSize bytes

/-! ## Constant and flag helpers -/

namespace EncoderGetInputBufferSize

/-- encoder.c:392-395. -/
def spec : ReturnSpec where
  pre := fun args _ => match args with | [_] => True | _ => False
  post := fun args state result final =>
    match args with
    | [_] => result = 256 ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderGetInputBufferSize

namespace EncoderGetInputOffset

/-- encoder.c:388-390. -/
def spec : ReturnSpec where
  pre := fun args _ => match args with | [_] => True | _ => False
  post := fun args state result final =>
    match args with
    | [_] => result = 256 ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderGetInputOffset

namespace EncoderGetLookaheadSize

/-- encoder.c:397-400. -/
def spec : ReturnSpec where
  pre := fun args _ => match args with | [_] => True | _ => False
  post := fun args state result final =>
    match args with
    | [_] => result = 16 ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderGetLookaheadSize

namespace EncoderIsFinishing

/-- encoder.c:441-443. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse] => EncoderBlock state hse
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse] =>
        result = BV.binaryTotal 8 .and (encOf state hse).flags Encoder.FLAG_IS_FINISHING ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderIsFinishing

namespace EncoderCanTakeByte

/-- encoder.c:445-447. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [_, _, outputSize] => RegionValid state outputSize 1
    | _ => False
  post := fun args state result final =>
    match args with
    | [_, bufSize, outputSize] =>
        result = (if BV.relation 64 .ult (cell state outputSize) bufSize then 1 else 0) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderCanTakeByte

/-! ## Bits out -/

namespace EncoderPushBits

/-- encoder.c:549-575: at most 8 bits, so at most one byte out. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [hse, count, _, buf, bufSize, outputSize] =>
        EncoderPushReady state hse buf bufSize outputSize ∧ 0 ≤ count ∧ count ≤ 8
    | _ => False
  post := fun args state final =>
    match args with
    | [hse, count, bits, buf, _, outputSize] =>
        let step := pushBits (encOf state hse) count bits
        final = withMemory state (encoderOutputMemory state hse step.1 buf outputSize step.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end EncoderPushBits

namespace EncoderAddTagBit

/-- encoder.c:383-386. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [hse, buf, bufSize, outputSize, _] => EncoderPushReady state hse buf bufSize outputSize
    | _ => False
  post := fun args state final =>
    match args with
    | [hse, buf, _, outputSize, tag] =>
        let step := pushBits (encOf state hse) 1 tag
        final = withMemory state (encoderOutputMemory state hse step.1 buf outputSize step.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end EncoderAddTagBit

namespace EncoderPushOutgoingBits

/-- encoder.c:528-545. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse, buf, bufSize, outputSize] => EncoderPushReady state hse buf bufSize outputSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse, buf, _, outputSize] =>
        let step := pushOutgoingBits (encOf state hse)
        result = step.1 ∧
          final = withMemory state (encoderOutputMemory state hse step.2.1 buf outputSize step.2.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderPushOutgoingBits

namespace EncoderPushLiteralByte

/-- encoder.c:577-584. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [hse, buf, bufSize, outputSize] => EncoderPushReady state hse buf bufSize outputSize
    | _ => False
  post := fun args state final =>
    match args with
    | [hse, buf, _, outputSize] =>
        let step := pushLiteralByte (encOf state hse)
        final = withMemory state (encoderOutputMemory state hse step.1 buf outputSize step.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end EncoderPushLiteralByte

/-! ## Buffer management -/

namespace EncoderDoIndexing

/-- encoder.c:402-439. `last` is 256 arena cells, released on return. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [hse] => EncoderReady state hse ∧ EncoderArena state hse 256
    | _ => False
  post := fun args state final =>
    match args with
    | [hse] =>
        ∃ contents : List Int, final = withMemory state contents ∧
          AgreeBelow contents (putEncMem (memory state) hse (doIndexing (encOf state hse)))
            (state.vars "heap_top")
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end EncoderDoIndexing

namespace EncoderSaveBacklog

/-- encoder.c:586-604. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [hse] => EncoderReady state hse
    | _ => False
  post := fun args state final =>
    match args with
    | [hse] => final = putEnc state hse (saveBacklog (encOf state hse))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end EncoderSaveBacklog

namespace EncoderFindLongestMatch

/-- encoder.c:451-526, the index branch: no match, or a match of at least two
bytes (the break-even point) in the window of 256 bytes before `end`, its length
stored through `match_length`. Only soundness: the match need not be the
longest. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse, start, end_, maxlen, matchLength] =>
        let e := encOf state hse
        EncoderReady state hse ∧ IndexSound e ∧
          256 ≤ end_ ∧ end_ < 256 + e.inputSize ∧ start = end_ - 256 ∧
          1 ≤ maxlen ∧ maxlen ≤ 16 ∧ end_ + maxlen ≤ 256 + e.inputSize ∧
          RegionValid state matchLength 1 ∧ Disjoint hse Encoder.size matchLength 1
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse, _, end_, maxlen, matchLength] =>
        let e := encOf state hse
        (result = MATCH_NOT_FOUND ∧ final = state) ∨
          ∃ length : Int, 2 ≤ length ∧ length ≤ maxlen ∧ 1 ≤ result ∧ result ≤ 256 ∧
            (∀ i : Nat, (i : Int) < length →
              BV.norm 8 (e.buffer.getD (end_ - result + i).toNat 0) =
                BV.norm 8 (e.buffer.getD (end_ + i).toNat 0)) ∧
            final = setCell state matchLength length
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderFindLongestMatch

/-! ## The states -/

namespace EncoderStStepSearch

/-- encoder.c:260-301. `match_length` is one arena cell, released on return. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse] => EncoderReady state hse ∧ IndexSound (encOf state hse) ∧ EncoderArena state hse 1
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse] =>
        let e := encOf state hse
        ∃ (found : Option (Int × Int)) (contents : List Int),
          MatchFound e found ∧ result = (stStepSearch e found).1 ∧
            final = withMemory state contents ∧
            AgreeBelow contents (putEncMem (memory state) hse (stStepSearch e found).2)
              (state.vars "heap_top")
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderStStepSearch

namespace EncoderStYieldTagBit

/-- encoder.c:303-318. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse, buf, bufSize, outputSize] => EncoderOutputReady state hse buf bufSize outputSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse, buf, bufSize, outputSize] =>
        let step := stYieldTagBit (encOf state hse) (cell state outputSize) bufSize
        result = step.1 ∧
          final = withMemory state (encoderOutputMemory state hse step.2.1 buf outputSize step.2.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderStYieldTagBit

namespace EncoderStYieldLiteral

/-- encoder.c:320-328. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse, buf, bufSize, outputSize] => EncoderOutputReady state hse buf bufSize outputSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse, buf, bufSize, outputSize] =>
        let step := stYieldLiteral (encOf state hse) (cell state outputSize) bufSize
        result = step.1 ∧
          final = withMemory state (encoderOutputMemory state hse step.2.1 buf outputSize step.2.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderStYieldLiteral

namespace EncoderStYieldBrIndex

/-- encoder.c:330-344. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse, buf, bufSize, outputSize] => EncoderOutputReady state hse buf bufSize outputSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse, buf, bufSize, outputSize] =>
        let step := stYieldBrIndex (encOf state hse) (cell state outputSize) bufSize
        result = step.1 ∧
          final = withMemory state (encoderOutputMemory state hse step.2.1 buf outputSize step.2.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderStYieldBrIndex

namespace EncoderStYieldBrLength

/-- encoder.c:346-360. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse, buf, bufSize, outputSize] => EncoderOutputReady state hse buf bufSize outputSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse, buf, bufSize, outputSize] =>
        let step := stYieldBrLength (encOf state hse) (cell state outputSize) bufSize
        result = step.1 ∧
          final = withMemory state (encoderOutputMemory state hse step.2.1 buf outputSize step.2.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderStYieldBrLength

namespace EncoderStSaveBacklog

/-- encoder.c:362-366. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse] => EncoderReady state hse
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse] =>
        result = Encoder.NOT_FULL ∧ final = putEnc state hse (saveBacklog (encOf state hse))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderStSaveBacklog

namespace EncoderStFlushBitBuffer

/-- encoder.c:368-381. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse, buf, bufSize, outputSize] => EncoderOutputReady state hse buf bufSize outputSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse, buf, bufSize, outputSize] =>
        let step := stFlushBitBuffer (encOf state hse) (cell state outputSize) bufSize
        result = step.1 ∧
          final = withMemory state (encoderOutputMemory state hse step.2.1 buf outputSize step.2.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderStFlushBitBuffer

/-! ## Entry points -/

namespace EncoderReset

/-- encoder.c:118-135. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [hse] => EncoderBlock state hse
    | _ => False
  post := fun args state final =>
    match args with
    | [hse] => final = putEnc state hse (reset (encOf state hse))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end EncoderReset

namespace EncoderSink

/-- encoder.c:137-166. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse, inBuf, size, inputSize] =>
        EncoderReady state hse ∧ 1 ≤ inBuf ∧ 1 ≤ inputSize ∧ FitsSize size ∧
          RegionValid state inBuf size ∧ RegionValid state inputSize 1 ∧
          PairwiseDisjoint [(hse, Encoder.size), (inBuf, size), (inputSize, 1)]
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse, inBuf, size, inputSize] =>
        let step := sink (encOf state hse) (region state inBuf size) size
        result = step.1 ∧
          final = withMemory state
            (match step.2.2 with
              | some count => (putEncMem (memory state) hse step.2.1).set inputSize.toNat count
              | none => memory state)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderSink

namespace EncoderPoll

/-- encoder.c:190-250: Memory agrees with the model's below `heap_top`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse, outBuf, outBufSize, outputSize] =>
        EncoderReady state hse ∧ 1 ≤ outBuf ∧ 1 ≤ outputSize ∧ 0 < outBufSize ∧
          OutputArea state hse Encoder.size outBuf outBufSize outputSize ∧
          EncoderArena state hse 256 ∧
          outBuf + outBufSize ≤ state.vars "heap_top" ∧ outputSize + 1 ≤ state.vars "heap_top"
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse, outBuf, outBufSize, outputSize] =>
        ∃ (e : Enc) (bytes contents : List Int),
          EncRun outBufSize (encOf state hse) [] e bytes result ∧
            final = withMemory state contents ∧
            AgreeBelow contents
              (emitBytes ((putEncMem (memory state) hse e).set outputSize.toNat 0)
                outBuf outputSize bytes)
              (state.vars "heap_top")
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderPoll

namespace EncoderFinish

/-- encoder.c:252-258. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hse] => EncoderBlock state hse
    | _ => False
  post := fun args state result final =>
    match args with
    | [hse] =>
        result = (finish (encOf state hse)).1 ∧ final = putEnc state hse (finish (encOf state hse)).2
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncoderFinish

end LHL.Bench.Clib.Heatshrink.IntermediateSpecs
