-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Heatshrink.Code
import LHL.Bench.Clib.Heatshrink.Defs.Layout

section
/- Everything `TCB.roundTripCorrect` mentions, and nothing else: memory regions,
the round-trip pre- and postcondition, the `main` driver, the function table
(the transcription in `LHL.Bench.Clib.Heatshrink.Code`) and the program.

Sink the whole input into the encoder, calling
`finish` once all of it is sunk, polling after every sink until the poll stops
returning `MORE`, then the same with the decoder over the compressed bytes.
Each of the test's assertions clears `rt_ok`: a negative sink or poll result,
a poll that ends other than `EMPTY`, a final `finish` other than `DONE`.
-/

namespace LHL.Bench.Clib.Heatshrink.TCB

open LHL LHL.Bench.Clib
def memory (state : Globals) : List Int := state.arrs "mem"

def region (state : Globals) (base length : Int) : List Int :=
  (memory state).drop base.toNat |>.take length.toNat

def RegionValid (state : Globals) (base length : Int) : Prop :=
  0 ≤ base ∧ 0 ≤ length ∧ base.toNat + length.toNat ≤ (memory state).length

def ByteString (values : List Int) : Prop :=
  ∀ value ∈ values, 0 ≤ value ∧ value < 256

/-- Values of C's 64-bit `size_t`. -/
def FitsSize (value : Int) : Prop :=
  0 ≤ value ∧ value < 18446744073709551616

def Disjoint (left leftLength right rightLength : Int) : Prop :=
  left + leftLength ≤ right ∨ right + rightLength ≤ left

def PairwiseDisjoint : List (Int × Int) → Prop
  | [] => True
  | (base, length) :: rest =>
      (∀ other ∈ rest, Disjoint base length other.1 other.2) ∧ PairwiseDisjoint rest

/-- A caller-owned region past the null cell and below the arena. -/
def RegionBefore (state : Globals) (arenaBase base length : Int) : Prop :=
  1 ≤ base ∧ RegionValid state base length ∧ base + length ≤ arenaBase

/-- More than the compressed size can reach: at most nine bits per input byte
(a literal), so `⌈9n/8⌉ ≤ n + n/8 + 1` bytes, and one byte of slack.

Both capacities need slack. A poll that cannot advance returns `MORE` whenever
the bytes it wrote fill the buffer it was given, so a buffer that the output
fills exactly is followed by a poll of size zero: The encoder answers `MISUSE`. -/
def compressBound (sourceLen : Int) : Int := sourceLen + sourceLen / 8 + 2

/-! ## The driver -/

/-! ## The claim -/

def roundTripPre (state : Globals) : Prop :=
  let hse := state.vars "rt_hse"
  let hsd := state.vars "rt_hsd"
  let source := state.vars "rt_source"
  let sourceLen := state.vars "rt_source_len"
  let compressed := state.vars "rt_compressed"
  let compressedCap := state.vars "rt_compressed_cap"
  let output := state.vars "rt_output"
  let outputCap := state.vars "rt_output_cap"
  let countPtr := state.vars "rt_count_ptr"
  let arenaBase := state.vars "rt_arena_base"
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    ByteString (region state source sourceLen) ∧
    FitsSize sourceLen ∧ FitsSize compressedCap ∧ FitsSize outputCap ∧
    compressBound sourceLen ≤ compressedCap ∧ sourceLen < outputCap ∧
    256 ≤ state.vars "mem_cap" - arenaBase ∧
    RegionBefore state arenaBase hse Encoder.size ∧
    RegionBefore state arenaBase hsd Decoder.size ∧
    RegionBefore state arenaBase source sourceLen ∧
    RegionBefore state arenaBase compressed compressedCap ∧
    RegionBefore state arenaBase output outputCap ∧
    RegionBefore state arenaBase countPtr 1 ∧
    PairwiseDisjoint [(hse, Encoder.size), (hsd, Decoder.size), (source, sourceLen),
      (compressed, compressedCap), (output, outputCap), (countPtr, 1)]

def roundTripPost (state final : Globals) : Prop :=
  let source := state.vars "rt_source"
  let sourceLen := state.vars "rt_source_len"
  let output := state.vars "rt_output"
  let outputLen := final.vars "rt_output_len"
  final.vars "rt_ok" = 1 ∧
    final.vars "rt_compressed_len" ≤ state.vars "rt_compressed_cap" ∧
    outputLen = sourceLen ∧
    region final source sourceLen = region state source sourceLen ∧
    region final output outputLen = region state source sourceLen

/-- The heatshrink round trip: Relational and fuel-free. -/
def roundTrip : ProgramSpec where
  pre := roundTripPre
  post := roundTripPost

def roundTripCorrect : Prop := roundTrip.holds roundTripProgram

end LHL.Bench.Clib.Heatshrink.TCB
end
