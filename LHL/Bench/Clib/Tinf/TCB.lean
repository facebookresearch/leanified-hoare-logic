-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.Defs.Layout
import LHL.Bench.Clib.Tinf.Defs.StaticMemory
import LHL.Bench.Clib.Tinf.Defs.Adler32
import LHL.Bench.Clib.Zlib.Format

section
/- Everything `TCB.zlibUncompressCorrect` mentions, and nothing else: memory
regions, the pre- and postcondition, the `main` driver, the function table
(the transcription in `LHL.Bench.Clib.Tinf.Code`), the program, and the
independent decoder `LHL.Bench.Clib.Zlib.ZlibFormat` (`Zlib/Format.lean`) the
postcondition compares with.

`main` makes the call tinf documents (tinf.h:100-116): `*destLen` holds the
capacity of `dest` on entry, `sourceLen` bytes of `source` are the input.
The input is any byte string (malicious or truncated included) and the
capacity any `unsigned int`.

What tinf reads. `tinf_zlib_uncompress` checks the two header bytes, takes the
Adler-32 trailer from the last four bytes of the input wherever the deflate
stream ends, and inflates the `sourceLen - 6` bytes between them; the inflater
stops after the final block and never looks at the bytes that follow it. So
tinf accepts, besides a zlib stream, a zlib stream with any bytes inserted
between the end of its deflate data and its trailer. `zlibConsumed input k`
is what tinf read when its inflater read `k` bytes: the header, those `k`
bytes, the trailer. `ZlibFormat.decode` accepts at most one `k` for a given
input (its deflate data must end in the last byte before the trailer, and
decoding is prefix-determined).

The claim, in three parts:

* safety: no fault (no out-of-bounds access, no failed `assert`, no stack
  exhaustion), and the result is `TINF_OK` or `TINF_DATA_ERROR` (the wrapper
  turns every inflate error, `TINF_BUF_ERROR` included, into
  `TINF_DATA_ERROR`); the input is not modified;
* agreement: on `TINF_OK`, `*destLen` is at most the capacity, and whenever
  `ZlibFormat` decodes the bytes tinf consumed, the output is that decoding;
* completeness: whenever `ZlibFormat` decodes the whole input to a plain text
  that fits the capacity, tinf returns `TINF_OK` with that plain text.

Agreement is not the stronger "on `TINF_OK`, `ZlibFormat` decodes the
consumed bytes to the output": that statement is false. RFC 1951 (3.2.7)
allows a dynamic block whose distance code has no code at all (`HDIST` 1, its
one length 0) when the block holds literals only; tinf and zlib accept it,
`ZlibFormat.validCodeLengths` (non-zero maximum required) rejects it. Example:
`780105c0010900000080a0adf57f847400024b0125`, which tinf and Python's zlib
decode to `aba` and `ZlibFormat.decode` rejects. Relaxing that guard of
`Format.lean` for distance codes would make the stronger statement true.
-/

namespace LHL.Bench.Clib.Tinf.TCB

open LHL LHL.Bench.Clib
def memory (state : Globals) : List Int := state.arrs "mem"

def region (state : Globals) (base length : Int) : List Int :=
  (memory state).drop base.toNat |>.take length.toNat

def RegionValid (state : Globals) (base length : Int) : Prop :=
  0 ≤ base ∧ 0 ≤ length ∧ base.toNat + length.toNat ≤ (memory state).length

def ByteString (values : List Int) : Prop :=
  ∀ value ∈ values, 0 ≤ value ∧ value < 256

/-- Values of C's 32-bit `unsigned int`, the type of `sourceLen` and
`*destLen`. -/
def FitsUInt (value : Int) : Prop :=
  0 ≤ value ∧ value < 4294967296

def Disjoint (left leftLength right rightLength : Int) : Prop :=
  left + leftLength ≤ right ∨ right + rightLength ≤ left

def PairwiseDisjoint : List (Int × Int) → Prop
  | [] => True
  | (base, length) :: rest =>
      (∀ other ∈ rest, Disjoint base length other.1 other.2) ∧ PairwiseDisjoint rest

/-- `mem_cap` is the memory's length, the static tables are in place, and the
arena starts after them. -/
def MemoryReadyAt (state : Globals) (arenaBase : Int) : Prop :=
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    StaticMemory.firstFree ≤ arenaBase ∧ arenaBase ≤ state.vars "mem_cap" ∧
    (memory state).take StaticMemory.image.length = StaticMemory.image

/-- A caller-owned region after the static tables and below the arena. -/
def RegionBefore (state : Globals) (arenaBase base length : Int) : Prop :=
  StaticMemory.firstFree ≤ base ∧ RegionValid state base length ∧ base + length ≤ arenaBase

/-- What tinf read of `input` when its inflater read `k` bytes: the two header
bytes, the first `k` bytes of the deflate data, the four-byte trailer. -/
def zlibConsumed (input : List Int) (k : Nat) : List Int :=
  input.take (2 + k) ++ input.drop (input.length - 4)

/-! ## The driver -/

/-! ## The claim -/

def zlibUncompressPre (state : Globals) : Prop :=
  let source := state.vars "tz_source"
  let sourceLen := state.vars "tz_source_len"
  let dest := state.vars "tz_dest"
  let destCap := state.vars "tz_dest_cap"
  let destLenPtr := state.vars "tz_dest_len_ptr"
  let arenaBase := state.vars "tz_arena_base"
  MemoryReadyAt state arenaBase ∧
    ByteString (region state source sourceLen) ∧
    FitsUInt sourceLen ∧ FitsUInt destCap ∧
    stackCells ≤ state.vars "mem_cap" - arenaBase ∧
    RegionBefore state arenaBase source sourceLen ∧
    RegionBefore state arenaBase dest destCap ∧
    RegionBefore state arenaBase destLenPtr 1 ∧
    PairwiseDisjoint [(source, sourceLen), (dest, destCap), (destLenPtr, 1)]

def zlibUncompressPost (state final : Globals) : Prop :=
  let source := state.vars "tz_source"
  let sourceLen := state.vars "tz_source_len"
  let dest := state.vars "tz_dest"
  let destCap := state.vars "tz_dest_cap"
  let input := region state source sourceLen
  let res := final.vars "tz_res"
  let outLen := final.vars "tz_dest_len"
  let output := region final dest outLen
  region final source sourceLen = input ∧
    (res = TINF_OK ∨ res = TINF_DATA_ERROR) ∧
    (res = TINF_OK →
      0 ≤ outLen ∧ outLen ≤ destCap ∧
        ∀ (k : Nat) (plain : List Int), k + 6 ≤ input.length →
          LHL.Bench.Clib.Zlib.ZlibFormat.Decodes (zlibConsumed input k) plain → output = plain) ∧
    (∀ plain : List Int, LHL.Bench.Clib.Zlib.ZlibFormat.Decodes input plain →
      plain.length ≤ destCap → res = TINF_OK ∧ outLen = plain.length ∧ output = plain)

/-- tinf's zlib decompressor on any input and capacity: no fault, and its
result agrees with the independent decoder `ZlibFormat` on everything that
decoder accepts. Relational and fuel-free. -/
def zlibUncompress : ProgramSpec where
  pre := zlibUncompressPre
  post := zlibUncompressPost

def zlibUncompressCorrect : Prop := zlibUncompress.holds zlibUncompressProgram

end LHL.Bench.Clib.Tinf.TCB
end
