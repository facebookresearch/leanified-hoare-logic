-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Compress2
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Inflate
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Uncompress2

/-!
# `uncompress2`: contract

The contract of `Uncompress2`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Uncompress2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
/-- Successful `uncompress2` contract specialised to the round-trip driver.
-/
def roundTripUncompress2 (decodes : Inflate.DecodeRelation) : ReturnSpec where
  pre := fun args state =>
    args = [state.vars "rt_output", state.vars "rt_dest_len_ptr",
      state.vars "rt_compressed", state.vars "rt_source_len_ptr"] ∧
      Compress2.roundTripUncompressPre decodes state
  post := fun _ state result final =>
    result = Z_OK ∧
      decompressionPost decodes state (state.vars "rt_output")
        (state.vars "rt_dest_len_ptr") (state.vars "rt_compressed")
        (state.vars "rt_source_len_ptr") result final ∧
      PutByte.cell final (state.vars "rt_source_len_ptr") =
        PutByte.cell state (state.vars "rt_source_len_ptr") ∧
      PutByte.cell final (state.vars "rt_dest_len_ptr") = state.vars "rt_source_len" ∧
      Compress2.RoundTripInputsPreserved state final ∧
      RegionValid final (state.vars "rt_dest_len_ptr") 1 ∧
      ByteString (region final (state.vars "rt_compressed")
        (PutByte.cell state (state.vars "rt_source_len_ptr")))

/-- `roundTripUncompress2` as a `Contract` of `LHL/Core.lean`. -/
def roundTripUncompress2Contract (decodes : Inflate.DecodeRelation) : Contract := ReturnSpec.toContract (roundTripUncompress2 decodes)
/-- Only the precondition
is strengthened to state all facts on which success and framing depend. -/
def roundTripUncompress2Strong (decodes : Inflate.DecodeRelation) : ReturnSpec where
  pre := fun args state =>
    args = [state.vars "rt_output", state.vars "rt_dest_len_ptr",
      state.vars "rt_compressed", state.vars "rt_source_len_ptr"] ∧
      Compress2.roundTripUncompressPreStrong decodes state
  post := (roundTripUncompress2 decodes).post

/-- `roundTripUncompress2Strong` as a `Contract` of `LHL/Core.lean`. -/
def roundTripUncompress2StrongContract (decodes : Inflate.DecodeRelation) : Contract := ReturnSpec.toContract (roundTripUncompress2Strong decodes)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Uncompress2
end
