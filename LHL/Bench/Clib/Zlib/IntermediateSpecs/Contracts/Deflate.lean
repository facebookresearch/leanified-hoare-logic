-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Deflate
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateSlow
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `deflate`: contract

The contract of `Deflate`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def roundTripSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, flush] =>
        Ready state strm flush ∧
          PendingCallReady state (PutByte.cell state (strm + ZStream.state)) flush ∧
          RoundTripBudget state strm ∧
          RoundTripOutputReady state strm ∧
          RoundTripCallCreditReady state
            (PutByte.cell state (strm + ZStream.state)) ∧
          RoundTripProgressReady state strm flush ∧
          DeflateSlow.RoundTripWindow15Ready state strm ∧
          DeflateSlow.RoundTripOutputLayout state strm ∧
          DeflateSlow.RoundTripDefaultConfig state (PutByte.cell state (strm + ZStream.state)) ∧
          RoundTripPendingBoundary state strm flush ∧
          ¬ Rejected state strm flush
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, flush] => RoundTripPost state final strm flush result
    | _ => False

/-- `roundTripSpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def roundTripContract : Contract :=
  ReturnSpec.toContractFrame roundTripSpec ["block_buf", "block_full", "bstate", "checked", "checksum", "err", "flush", "flush_rank", "hash_head", "header", "inserting", "left", "level_flags", "match_len", "max_insert", "old_flush", "old_rank", "previous", "running", "scan", "scanning", "source_len", "state_ptr", "stored_len", "strend", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def phaseAwareProducerDeflateSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, flush] =>
        IntermediateSpecs.Deflate.CoreReady state strm flush ∧
          DeflateDriverBoundary.PendingCallReady state
              (PutByte.cell state (strm + ZStream.state)) flush ∧
          IntermediateSpecs.Deflate.Compress2.ProducerCallState state strm ∧
          IntermediateSpecs.Deflate.ProducerBackendCursor state strm ∧
          IntermediateSpecs.Deflate.PhaseAwarePendingSafety state strm
            flush
    | _ => False
  post := fun args before result after =>
    match args with
    | [strm, flush] =>
        PhaseAwareProducerPost before after strm flush result
    | _ => False

/-- `phaseAwareProducerDeflateSpec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def phaseAwareProducerDeflateContract : Contract :=
  ReturnSpec.toContractFrame phaseAwareProducerDeflateSpec ["err", "flush", "left", "source_len"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Precondition: the ordinary phase-aware producer precondition and the
structural round-trip call facts.  There is no `DriverSafety` and no
`¬ Rejected`. -/
def RoundTripPhasePre (state : Globals) (strm flush : Int) : Prop :=
  phaseAwareProducerDeflateSpec.pre [strm, flush] state ∧
    RoundTripCallStructure state strm flush
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- A `deflate`-shaped return specification from a precondition and a
postcondition on `[strm, flush]`. -/
def pairSpec (pre : Globals → Int → Int → Prop)
    (post : Globals → Globals → Int → Int → Int → Prop) : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, flush] => pre state strm flush
    | _ => False
  post := fun args before result after =>
    match args with
    | [strm, flush] => post before after strm flush result
    | _ => False

/-- `pairSpec` as a `Contract` of `LHL/Core.lean`. -/
def pairContract (pre : Globals → Int → Int → Prop)
    (post : Globals → Globals → Int → Int → Int → Prop) : Contract := ReturnSpec.toContract (pairSpec pre post)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def RoundTripTerminalPost (before after : Globals)
    (strm flush result : Int) : Prop :=
  IntermediateSpecs.Deflate.roundTripSpec.post
      [strm, flush] before result after ∧
    (result = Constants.Z_OK →
      IntermediateSpecs.Deflate.FinishDrainReady after
          (PutByte.cell after (strm + ZStream.state)) flush →
        DrainOutputSlack after strm) ∧
    (result = Constants.Z_OK →
      IntermediateSpecs.Deflate.FinishDrainReady after
          (PutByte.cell after (strm + ZStream.state)) flush →
        PutByte.cell after (strm + ZStream.availIn) = 0) ∧
    (result = Constants.Z_OK →
      TerminalCallSourceReady after
        (PutByte.cell after (strm + ZStream.state)) strm)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Post: the ordinary phase-aware post and the strengthened round-trip post
of the same execution. -/
def RoundTripPhasePost (before after : Globals) (strm flush result : Int) :
    Prop :=
  PhaseAwareProducerPost before after strm flush result ∧
    RoundTripTerminalPost before after strm flush result
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
variable (Carry : Globals → Int → Prop)

/-- Precondition: the phase-aware round-trip precondition and the caller
premise `ExtraC Carry`. -/
def PreC (state : Globals) (strm flush : Int) : Prop :=
  RoundTripPhasePre state strm flush ∧ ExtraC Carry state strm flush

/-- Post: the phase-aware round-trip post and, on `Z_OK`, the caller premise
at the returned state. -/
def PostC (before after : Globals) (strm flush result : Int) : Prop :=
  RoundTripPhasePost before after strm flush result ∧
    ExtraOkC Carry before after strm flush result

def roundTripSpecC : ReturnSpec := pairSpec (PreC Carry) (PostC Carry)

/-- `roundTripSpecC` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def roundTripSpecCContract : Contract :=
  ReturnSpec.toContractFrame (roundTripSpecC Carry) ["block_buf", "block_full", "bstate", "checked", "checksum", "err", "flush", "flush_rank", "hash_head", "header", "inserting", "left", "level_flags", "match_len", "max_insert", "old_flush", "old_rank", "previous", "running", "scan", "scanning", "source_len", "state_ptr", "stored_len", "strend", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
set_option autoImplicit false
open LHL LHL.Bench.Clib
/-- `deflate`'s round-trip contract under `Carry`. -/
abbrev spec : ReturnSpec := roundTripSpecC Carry

/-- `spec` as a `Contract` of `LHL/Core.lean`, for every value of the scalars it
names that are not globals (`toContractFrame`). -/
def contract : Contract :=
  ReturnSpec.toContractFrame spec ["block_buf", "block_full", "bstate", "checked", "checksum", "err", "flush", "flush_rank", "hash_head", "header", "inserting", "left", "level_flags", "match_len", "max_insert", "old_flush", "old_rank", "previous", "running", "scan", "scanning", "source_len", "state_ptr", "stored_len", "strend", "strm"]
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Deflate
end
