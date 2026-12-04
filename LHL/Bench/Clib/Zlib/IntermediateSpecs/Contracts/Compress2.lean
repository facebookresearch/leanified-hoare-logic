-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Compress2
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Inflate
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `compress2`: contract

The contract of `Compress2`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Compress2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
/-- Successful `compress2` contract specialised to the round-trip driver.  -/
def roundTripCompress2 (decodes : Inflate.DecodeRelation) : ReturnSpec where
  pre := fun args state =>
    args = [state.vars "rt_compressed", state.vars "rt_dest_len_ptr",
      state.vars "rt_source", state.vars "rt_source_len", Z_DEFAULT_COMPRESSION] ∧
      roundTripCompressPre state
  post := fun _ state result final =>
    result = Z_OK ∧
      compressionPost decodes state (state.vars "rt_compressed")
        (state.vars "rt_dest_len_ptr") (state.vars "rt_source")
        (state.vars "rt_source_len") result final ∧
      RoundTripInputsPreserved state final ∧
      RegionValid final (state.vars "rt_dest_len_ptr") 1 ∧
      RegionValid final (state.vars "rt_source_len_ptr") 1 ∧
      FitsULong (PutByte.cell final (state.vars "rt_dest_len_ptr")) ∧
      ∀ initial, roundTripPre initial → state = prepareCompress initial →
        RoundTripPayloadPreserved initial (prepareUncompress state final) ∧
          roundTripUncompressPreStrong decodes (prepareUncompress state final)

/-- `roundTripCompress2` as a `Contract` of `LHL/Core.lean`. -/
def roundTripCompress2Contract (decodes : Inflate.DecodeRelation) : Contract := ReturnSpec.toContract (roundTripCompress2 decodes)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Compress2
end
