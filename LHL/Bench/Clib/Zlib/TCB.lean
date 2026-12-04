-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Defs.Compress

section
/- Everything the statement `TCB.roundTripCorrect` mentions, and nothing else:
memory regions, the round-trip pre/postcondition, the `main` driver, the exact
function table (the transcribed C code in `LHL.Bench.Clib.Zlib.Code`) and the
program built from it.  -/

namespace LHL.Bench.Clib.Zlib.TCB

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
def memory (state : Globals) : List Int := state.arrs "mem"

def region (state : Globals) (base length : Int) : List Int :=
  (memory state).drop base.toNat |>.take length.toNat

def RegionValid (state : Globals) (base length : Int) : Prop :=
  0 ≤ base ∧ 0 ≤ length ∧ base.toNat + length.toNat ≤ (memory state).length

def ByteString (values : List Int) : Prop :=
  ∀ value ∈ values, 0 ≤ value ∧ value < 256

/-- Values represented by zlib's 64-bit `uLong`/`uLongf` types.  The
transcription uses unbounded integers for pointers and explicit `BitVec 64`
operations for these scalar lengths, so specifications must record the source
type's range before a cast can be treated as value-preserving. -/
def FitsULong (value : Int) : Prop :=
  0 ≤ value ∧ value < 18446744073709551616

def Disjoint (left leftLength right rightLength : Int) : Prop :=
  left + leftLength ≤ right ∨ right + rightLength ≤ left

def PairwiseDisjoint : List (Int × Int) → Prop
  | [] => True
  | (base, length) :: rest =>
      (∀ other ∈ rest, Disjoint base length other.1 other.2) ∧
        PairwiseDisjoint rest

/-- The shared memory agrees with its declared bound, `arenaBase` is a valid
first temporary address, and the immutable tables contain the committed data. -/
def MemoryReadyAt (state : Globals) (arenaBase : Int) : Prop :=
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    StaticMemory.firstFree ≤ arenaBase ∧ arenaBase ≤ state.vars "mem_cap" ∧
    (memory state).take StaticMemory.image.length = StaticMemory.image

/-- A caller-owned region below an explicit arena base. -/
def RegionBefore (state : Globals) (arenaBase base length : Int) : Prop :=
  StaticMemory.firstFree ≤ base ∧ RegionValid state base length ∧
    base + length ≤ arenaBase

/-- `compressBound()` from `compress.c`, stated over the non-negative lengths
admitted below; shifts of an unsigned length are divisions by these powers of
two. -/
def compressBound (sourceLen : Int) : Int :=
  sourceLen + sourceLen / 4096 + sourceLen / 16384 + sourceLen / 33554432 + 13

/-! ## End-to-end round trip -/

def roundTripPre (state : Globals) : Prop :=
  let source := state.vars "rt_source"
  let sourceLen := state.vars "rt_source_len"
  let compressed := state.vars "rt_compressed"
  let compressedCap := state.vars "rt_compressed_cap"
  let output := state.vars "rt_output"
  let outputCap := state.vars "rt_output_cap"
  let destLen := state.vars "rt_dest_len_ptr"
  let sourceLenPtr := state.vars "rt_source_len_ptr"
  let arenaBase := state.vars "rt_arena_base"
  MemoryReadyAt state arenaBase ∧ ByteString (region state source sourceLen) ∧
    FitsULong sourceLen ∧ FitsULong compressedCap ∧ FitsULong outputCap ∧
    compressBound sourceLen ≤ compressedCap ∧ sourceLen ≤ outputCap ∧
    400000 ≤ state.vars "mem_cap" - arenaBase ∧
    RegionBefore state arenaBase source sourceLen ∧
    RegionBefore state arenaBase compressed compressedCap ∧
    RegionBefore state arenaBase output outputCap ∧
    RegionBefore state arenaBase destLen 1 ∧
    RegionBefore state arenaBase sourceLenPtr 1 ∧
    PairwiseDisjoint [(source, sourceLen), (compressed, compressedCap),
      (output, outputCap), (destLen, 1), (sourceLenPtr, 1)]

def roundTripPost (state final : Globals) : Prop :=
  let source := state.vars "rt_source"
  let sourceLen := state.vars "rt_source_len"
  let compressed := state.vars "rt_compressed"
  let compressedCap := state.vars "rt_compressed_cap"
  let output := state.vars "rt_output"
  let compressedLen := final.vars "rt_compressed_len"
  let outputLen := final.vars "rt_output_len"
  final.vars "rt_compress_status" = Z_OK ∧
    final.vars "rt_uncompress_status" = Z_OK ∧
    0 ≤ compressedLen ∧ compressedLen ≤ compressedCap ∧
    outputLen = sourceLen ∧
    region final source sourceLen = region state source sourceLen ∧
    region final output outputLen = region state source sourceLen ∧
    ByteString (region final compressed compressedLen)

/-- The central zlib benchmark claim: with valid disjoint caller buffers, a
successful complete compression followed by decompression reproduces the input.
-/
def roundTrip : ProgramSpec where
  pre := roundTripPre
  post := roundTripPost

def roundTripCorrect : Prop := roundTrip.holds roundTripProgram

end LHL.Bench.Clib.Zlib.TCB
end
