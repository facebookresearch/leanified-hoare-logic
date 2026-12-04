-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateHuff
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateSlow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `deflate_slow`: contract

The contract of `DeflateSlow`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def baseSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] =>
        DeflateHuff.StrategyReady state statePtr flush ∧
          SlowSafety (entered state statePtr flush) statePtr flush
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, flush] =>
        DeflateStored.StrategyPost state final statePtr flush result ∧
          LazyBounds final statePtr ∧
          UnchangedOutside state final statePtr
    | _ => False

/-- `baseSpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def baseContract : Contract :=
  ReturnSpec.toContractFrame baseSpec ["block_buf", "block_full", "flush", "hash_head", "inserting", "match_len", "max_insert", "running", "state_ptr", "stored_len", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def Ready (codecReady : CodecReady) (state : Globals)
    (statePtr flush : Int) : Prop :=
  DeflateSlow.baseSpec.pre [statePtr, flush] state ∧
    DeflateSlow.ProducerState state (DeflateSlowCodec.stream state statePtr) .open ∧
    codecReady state statePtr flush

/-- Exact source-side readiness for the Slow round-trip observation.  This is
not part of the public `deflate` precondition: -/
def RoundTripReady (codecReady : CodecReady) (state : Globals)
    (statePtr flush : Int) : Prop :=
  Ready codecReady state statePtr flush ∧
    DeflateSlow.RoundTripDefaultConfig state statePtr ∧
    DeflateSlow.RoundTripWindow15Ready state (DeflateSlowCodec.stream state statePtr) ∧
    DeflateSlow.RoundTripOutputLayout state (DeflateSlowCodec.stream state statePtr)

/-- Source-level contract retaining precisely the observations erased by the
canonical and resume Slow posts.  It is intended to be intersected with those
contracts for the same execution, not called independently. -/
def roundTripObservationSpec (codecReady : CodecReady) : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] => RoundTripReady codecReady state statePtr flush
    | _ => False
  post := fun args before result after =>
    match args with
    | [statePtr, _flush] => RoundTripObservation before after statePtr result
    | _ => False

/-- `roundTripObservationSpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def roundTripObservationContract (codecReady : CodecReady) : Contract :=
  ReturnSpec.toContractFrame (roundTripObservationSpec codecReady) ["block_buf", "block_full", "flush", "hash_head", "inserting", "left", "match_len", "max_insert", "running", "state_ptr", "stored_len", "strm"]
def ConditionalPost (codecReady : CodecReady) (before after : Globals)
    (statePtr flush result : Int) : Prop :=
  DeflateSlow.baseSpec.post [statePtr, flush] before result after ∧
    (Ready codecReady before statePtr flush →
      CodecProgress before after (DeflateSlowCodec.stream before statePtr) result)

def DeflateSlowCodec.spec (codecReady : CodecReady) : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] => DeflateSlow.baseSpec.pre [statePtr, flush] state
    | _ => False
  post := fun args before result after =>
    match args with
    | [statePtr, flush] =>
        ConditionalPost codecReady before after statePtr flush result
    | _ => False

/-- `DeflateSlowCodec.spec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def DeflateSlowCodec.contract (codecReady : CodecReady) : Contract :=
  ReturnSpec.toContractFrame (DeflateSlowCodec.spec codecReady) ["block_buf", "block_full", "flush", "hash_head", "inserting", "match_len", "max_insert", "running", "state_ptr", "stored_len", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Common strengthening of a canonical two-argument strategy contract.

The precondition retains the complete `Compress2Resume` package.  Its backend
component is already stated on `resumeBackendState`, so no additional pending
normalization is required here.
-/
def strategySpec (canonical : ReturnSpec)
    (discriminator : BackendDiscriminator) : ReturnSpec where
  pre := fun args state =>
    canonical.pre args state ∧
      match args with
      | [statePtr, flush] =>
          DeflateSlow.Compress2Resume state statePtr flush ∧
            discriminator state statePtr
      | _ => False
  post := fun args before result after =>
    canonical.post args before result after ∧
      match args with
      | [statePtr, flush] =>
            (ReturnsToCompressionLoop result →
              DeflateSlow.Compress2Resume after statePtr flush) ∧
            (ReturnsToDriverFlush result →
              DriverOutputSliceReady after statePtr)
      | _ => False

/-- `strategySpec` as a `Contract` of `LHL/Core.lean`. -/
def strategyContract (canonical : ReturnSpec)
    (discriminator : BackendDiscriminator) : Contract := ReturnSpec.toContract (strategySpec canonical discriminator)
/-- Strong local contract for `deflate_slow`. -/
def DeflateResume.slowSpec : ReturnSpec := strategySpec DeflateSlow.baseSpec SlowDiscriminator

/-- `DeflateResume.slowSpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def DeflateResume.slowContract : Contract :=
  ReturnSpec.toContractFrame DeflateResume.slowSpec ["block_buf", "block_full", "flush", "hash_head", "inserting", "match_len", "max_insert", "running", "state_ptr", "stored_len", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- It leaves
the neutral `DeflateResume` contract untouched, requires the exact raw driver
boundary at entry, and exposes only the two facts erased by that contract.
`pending = 0` is kept separate from `DriverResumeBoundary`: it is the actual
strategy-entry cursor, while the latter is the persistent next-call package. -/
def strategyBoundarySpec (canonical : ReturnSpec) : ReturnSpec where
  pre := fun args state =>
    canonical.pre args state ∧
      match args with
      | [statePtr, _flush] =>
          DriverResumeBoundary state statePtr ∧
            PutByte.cell state (statePtr + DeflateState.pending) = 0
      | _ => False
  post := fun args before result after =>
    canonical.post args before result after ∧
      match args with
      | [statePtr, flush] =>
          StrategyBoundaryProduced result after statePtr flush
      | _ => False

/-- `strategyBoundarySpec` as a `Contract` of `LHL/Core.lean`. -/
def strategyBoundaryContract (canonical : ReturnSpec) : Contract := ReturnSpec.toContract (strategyBoundarySpec canonical)
/-- Round-trip-only Slow boundary.  The exposed output byte rules out the
unflushed pending-literal finish corner without strengthening the canonical
driver-resume contract. -/
def slowRoundTripBoundarySpec : ReturnSpec where
  pre := fun args state =>
    IntermediateSpecs.DeflateSlow.DeflateResume.slowSpec.pre args state ∧
      match args with
      | [statePtr, _flush] =>
          DriverResumeBoundary state statePtr ∧
            PutByte.cell state (statePtr + DeflateState.pending) = 0 ∧
            0 < PutByte.cell state
              (PutByte.cell state (statePtr + DeflateState.strm) + ZStream.availOut)
      | _ => False
  post := (strategyBoundarySpec
    IntermediateSpecs.DeflateSlow.DeflateResume.slowSpec).post

/-- `slowRoundTripBoundarySpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def slowRoundTripBoundaryContract : Contract :=
  ReturnSpec.toContractFrame slowRoundTripBoundarySpec ["block_buf", "block_full", "flush", "hash_head", "inserting", "match_len", "max_insert", "running", "state_ptr", "stored_len", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.DeflateStrategyOutputCreditProof
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Add the source-indexed output credit to a canonical strategy contract.
The flush restriction is the exact pair selected by `compress2`; excluding
sync/full flushes is necessary because repeated short flushed blocks do not fit
the one-shot `compressBound` envelope. -/
def spec (canonical : ReturnSpec) : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] =>
        canonical.pre args state ∧
          (flush = Constants.Z_FINISH ∨ flush = Constants.Z_NO_FLUSH) ∧
          (flush = Constants.Z_FINISH → state.vars "source_len" = 0) ∧
          IntermediateSpecs.DeflateSlow.StoredOutputReadyStrict state statePtr ∧
          PutByte.cell state (statePtr + DeflateState.status) ≠
            DeflateState.FINISH_STATE
    | _ => False
  post := fun args before result after =>
    canonical.post args before result after ∧
      match args with
      | [statePtr, _flush] =>
          IntermediateSpecs.DeflateSlow.StrategyOutputCredit before after statePtr
            result
      | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def contract (canonical : ReturnSpec) : Contract :=
  ReturnSpec.toContractFrame (spec canonical) ["source_len"]
/-- This remains a strategy-local contract and does not strengthen the
public `compress2` precondition. -/
def slowSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, flush] =>
        IntermediateSpecs.DeflateSlow.DeflateResume.slowSpec.pre [statePtr, flush] state ∧
          DeflateSlow.FlushCreditReady state statePtr flush ∧
          IntermediateSpecs.DeflateSlow.StoredOutputReadyStrict state statePtr ∧
          (flush = Constants.Z_FINISH ∨ flush = Constants.Z_NO_FLUSH) ∧
          (flush = Constants.Z_FINISH → state.vars "source_len" = 0) ∧
          PutByte.cell state (statePtr + DeflateState.status) ≠
            DeflateState.FINISH_STATE
    | _ => False
  post := (spec DeflateSlow.baseSpec).post

/-- `slowSpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def slowContract : Contract :=
  ReturnSpec.toContractFrame slowSpec ["block_buf", "block_full", "flush", "hash_head", "inserting", "match_len", "max_insert", "running", "source_len", "state_ptr", "stored_len", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow.DeflateStrategyOutputCreditProof
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Intersection of the three independently verified views of a compression
strategy.  Requiring all three preconditions is intentional: the public
round-trip driver establishes the resume boundary and the quantitative
credit at the concrete dispatch site.  The postconditions then describe the
same terminating `BigStep`, so no replayed strategy execution is introduced. -/
def combinedStrategySpec (codec boundary credit : ReturnSpec) : ReturnSpec where
  pre := fun args state =>
    codec.pre args state ∧ boundary.pre args state ∧ credit.pre args state
  post := fun args before result after =>
    codec.post args before result after ∧
      boundary.post args before result after ∧
      credit.post args before result after

/-- `combinedStrategySpec` as a `Contract` of `LHL/Core.lean`. -/
def combinedStrategyContract (codec boundary credit : ReturnSpec) : Contract := ReturnSpec.toContract (combinedStrategySpec codec boundary credit)
def slowRoundTripStrategySpec : ReturnSpec :=
  combinedStrategySpec
    (DeflateSlowCodec.spec IntermediateSpecs.DeflateSlow.slowCodecReady)
    IntermediateSpecs.DeflateSlow.slowRoundTripBoundarySpec
    DeflateStrategyOutputCreditProof.slowSpec

/-- `slowRoundTripStrategySpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def slowRoundTripStrategyContract : Contract :=
  ReturnSpec.toContractFrame slowRoundTripStrategySpec ["block_buf", "block_full", "flush", "hash_head", "inserting", "match_len", "max_insert", "running", "source_len", "state_ptr", "stored_len", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- The operational/credit Slow contract paired with the source-level
round-trip observation contract. -/
def observedSlowStrategySpec : ReturnSpec where
  pre := fun args state =>
    IntermediateSpecs.DeflateSlow.slowRoundTripStrategySpec.pre args state ∧
      (DeflateSlow.roundTripObservationSpec
        IntermediateSpecs.DeflateSlow.slowCodecReady).pre args state
  post := fun args before result after =>
    IntermediateSpecs.DeflateSlow.slowRoundTripStrategySpec.post
        args before result after ∧
      (DeflateSlow.roundTripObservationSpec
        IntermediateSpecs.DeflateSlow.slowCodecReady).post
          args before result after

/-- `observedSlowStrategySpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def observedSlowStrategyContract : Contract :=
  ReturnSpec.toContractFrame observedSlowStrategySpec ["block_buf", "block_full", "flush", "hash_head", "inserting", "left", "match_len", "max_insert", "running", "source_len", "state_ptr", "stored_len", "strm"]
/-- Same-run Slow contract which additionally retains the public source-exit
trace.  The existential names the callee-local state hidden by `Func.exit`;
-/
def spec : ReturnSpec where
  pre := observedSlowStrategySpec.pre
  post := fun args before result after =>
    observedSlowStrategySpec.post args before result after ∧
      match args with
      | [statePtr, flush] =>
          ∃ callee,
            after = DeflateSlow.deflateSlow.exit before callee ∧
              IntermediateSpecs.DeflateSlow.SourceExitTrace
                (DeflateSlow.deflateSlow.enter before [statePtr, flush])
                statePtr (DeflateSlowCodec.stream before statePtr) flush
                result callee
      | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def contract : Contract :=
  ReturnSpec.toContractFrame spec ["block_buf", "block_full", "flush", "hash_head", "inserting", "left", "match_len", "max_insert", "running", "source_len", "state_ptr", "stored_len", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateSlow
end
