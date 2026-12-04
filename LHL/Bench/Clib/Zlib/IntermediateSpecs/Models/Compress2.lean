-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Inflate
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `compress2`: definitions

The definitions filed under `Compress2` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/Compress2.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Compress2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
def compressionPost (decodes : Inflate.DecodeRelation) (state : Globals)
    (dest destLen source sourceLen result : Int) (final : Globals) : Prop :=
  let capacity := PutByte.cell state destLen
  let produced := PutByte.cell final destLen
  region final source sourceLen = region state source sourceLen ∧
    (result = Z_OK →
      0 ≤ produced ∧ produced ≤ capacity ∧ RegionValid final dest produced ∧
        ByteString (region final dest produced) ∧
        decodes (region final dest produced) (region state source sourceLen))

def decompressionPre (state : Globals) (dest destLen source sourceLen : Int) : Prop :=
  let capacity := PutByte.cell state destLen
  let available := PutByte.cell state sourceLen
  GenBitlen.ArenaReady state ∧ FitsULong capacity ∧ FitsULong available ∧
    state.vars "heap_top" + ZStream.size + 1 + InflateState.size + 32 +
        32768 ≤
      state.vars "mem_cap" ∧
    ByteString (region state source available) ∧
    GenBitlen.UserRegion state source available ∧ GenBitlen.UserRegion state dest capacity ∧
    GenBitlen.UserRegion state destLen 1 ∧ GenBitlen.UserRegion state sourceLen 1 ∧
    PairwiseDisjoint
      [(source, available), (dest, capacity), (destLen, 1), (sourceLen, 1)]

/-- Scalar inputs and caller-owned source bytes that neither codec may change. -/
def RoundTripInputsPreserved (before after : Globals) : Prop :=
  (memory after).length = (memory before).length ∧
    after.vars "rt_arena_base" = before.vars "rt_arena_base" ∧
    after.vars "rt_source" = before.vars "rt_source" ∧
    after.vars "rt_source_len" = before.vars "rt_source_len" ∧
    after.vars "rt_compressed" = before.vars "rt_compressed" ∧
    after.vars "rt_compressed_cap" = before.vars "rt_compressed_cap" ∧
    after.vars "rt_output" = before.vars "rt_output" ∧
    after.vars "rt_output_cap" = before.vars "rt_output_cap" ∧
    after.vars "rt_dest_len_ptr" = before.vars "rt_dest_len_ptr" ∧
    after.vars "rt_source_len_ptr" = before.vars "rt_source_len_ptr" ∧
    after.vars "mem_cap" = before.vars "mem_cap" ∧
    after.vars "rt_compress_status" = before.vars "rt_compress_status" ∧
    after.vars "rt_uncompress_status" = before.vars "rt_uncompress_status" ∧
    after.vars "rt_compressed_len" = before.vars "rt_compressed_len" ∧
    after.vars "rt_output_len" = before.vars "rt_output_len" ∧
    region after (before.vars "rt_source") (before.vars "rt_source_len") =
      region before (before.vars "rt_source") (before.vars "rt_source_len")

/-- Payload identity across the administrative transition between the two API
calls.  -/
def RoundTripPayloadPreserved (before after : Globals) : Prop :=
  after.vars "rt_source" = before.vars "rt_source" ∧
    after.vars "rt_source_len" = before.vars "rt_source_len" ∧
    after.vars "rt_compressed" = before.vars "rt_compressed" ∧
    after.vars "rt_compressed_cap" = before.vars "rt_compressed_cap" ∧
    after.vars "rt_output" = before.vars "rt_output" ∧
    region after (before.vars "rt_source") (before.vars "rt_source_len") =
      region before (before.vars "rt_source") (before.vars "rt_source_len")

/-- The administrative state between the two calls: record compression's
result and length, release its temporary arena, then initialise the two length
cells consumed by `uncompress2`. -/
def prepareUncompress (caller compressedFinal : Globals) : Globals :=
  let produced := PutByte.cell compressedFinal (caller.vars "rt_dest_len_ptr")
  let withResult := compressedFinal.setVar "rt_compress_status" Z_OK
  let withLength := withResult.setVar "rt_compressed_len" produced
  let reset := withLength.setVar "heap_top" (caller.vars "rt_arena_base")
  let capacity := PutByte.setCell reset (caller.vars "rt_dest_len_ptr")
    (caller.vars "rt_output_cap")
  PutByte.setCell capacity (caller.vars "rt_source_len_ptr") produced

/-- Globals at the `compress2` call site after the driver has reset the arena and
written the destination capacity. -/
def prepareCompress (initial : Globals) : Globals :=
  PutByte.setCell (initial.setVar "heap_top" (initial.vars "rt_arena_base"))
    (initial.vars "rt_dest_len_ptr") (initial.vars "rt_compressed_cap")

def roundTripCompressPre (state : Globals) : Prop :=
  ∃ initial, roundTripPre initial ∧ state = prepareCompress initial

def roundTripUncompressPre (decodes : Inflate.DecodeRelation) (state : Globals) : Prop :=
  let output := state.vars "rt_output"
  let destLen := state.vars "rt_dest_len_ptr"
  let compressed := state.vars "rt_compressed"
  let sourceLenPtr := state.vars "rt_source_len_ptr"
  decompressionPre state output destLen compressed sourceLenPtr ∧
    decodes (region state compressed (PutByte.cell state sourceLenPtr))
      (region state (state.vars "rt_source") (state.vars "rt_source_len"))

/-- Exact assumptions under which the round-trip call to `uncompress2` is
required to succeed.  `roundTripUncompressPre` supplies the format relation and
the ordinary API buffer conditions; the remaining conjuncts are the frame,
output-capacity, and temporary-arena facts that its unconditional-success
postcondition needs. -/
def roundTripUncompressPreStrong (decodes : Inflate.DecodeRelation) (state : Globals) : Prop :=
  let plain := state.vars "rt_source"
  let plainLength := state.vars "rt_source_len"
  let compressed := state.vars "rt_compressed"
  let available := PutByte.cell state (state.vars "rt_source_len_ptr")
  let output := state.vars "rt_output"
  let capacity := PutByte.cell state (state.vars "rt_dest_len_ptr")
  let destLen := state.vars "rt_dest_len_ptr"
  let sourceLen := state.vars "rt_source_len_ptr"
  roundTripUncompressPre decodes state ∧
    FitsULong plainLength ∧
    GenBitlen.UserRegion state plain plainLength ∧
    plainLength ≤ capacity ∧
    state.vars "rt_compress_status" = Z_OK ∧
    state.vars "rt_compressed_len" = available ∧
    0 ≤ available ∧ available ≤ state.vars "rt_compressed_cap" ∧
    PairwiseDisjoint
      [(plain, plainLength), (compressed, available), (output, capacity),
       (destLen, 1), (sourceLen, 1)] ∧
    400000 ≤ state.vars "mem_cap" - state.vars "heap_top"
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Compress2
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Compress2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
def Window15Decodes : Inflate.DecodeRelation := fun encoded decoded =>
  ZlibFormat.Decodes encoded decoded ∧ Inflate.Window15Encoded encoded
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Compress2
end
