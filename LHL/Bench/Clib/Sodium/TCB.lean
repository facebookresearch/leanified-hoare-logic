-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sodium.Code
import LHL.Bench.Clib.Sodium.Defs.Constants

section
/- Everything `TCB.roundTripCorrect` mentions, and nothing else: memory regions,
the C macro `sodium_base64_ENCODED_LEN`, the round-trip pre- and
postcondition, the `main` driver, the function table (the transcription in
`LHL.Bench.Clib.Sodium.Code`) and the program.

`main` does what a C caller of the codecs does with a byte string `x` of `n`
bytes and a variant `v`:

    enc_len = sodium_base64_encoded_len(n, v);
    sodium_bin2base64(b64, sodium_base64_ENCODED_LEN(n, v), x, n, v);
    sodium_base642bin(b64_out, n, b64, strlen(b64), NULL, &bin_len, NULL, v);
    sodium_bin2hex(hex, 2 * n + 1, x, n);
    sodium_hex2bin(hex_out, n, hex, strlen(hex), NULL, &bin_len, NULL);

each buffer of exactly the size passed, the decoders writing into buffers of
exactly `n` bytes, with `ignore`, `b64_end` and `hex_end` null (so the whole
text must be consumed). The buffer sizes are inputs, fixed by the
precondition to the macro's value and to `2n + 1`, the documented minimum of
`sodium_bin2hex` (utils.h:62).
-/

namespace LHL.Bench.Clib.Sodium.TCB

open LHL LHL.Bench.Clib
def memory (state : Globals) : List Int := state.arrs "mem"

def region (state : Globals) (base length : Int) : List Int :=
  (memory state).drop base.toNat |>.take length.toNat

def RegionValid (state : Globals) (base length : Int) : Prop :=
  0 ≤ base ∧ 0 ≤ length ∧ base.toNat + length.toNat ≤ (memory state).length

def ByteString (values : List Int) : Prop :=
  ∀ value ∈ values, 0 ≤ value ∧ value < 256

def Disjoint (left leftLength right rightLength : Int) : Prop :=
  left + leftLength ≤ right ∨ right + rightLength ≤ left

def PairwiseDisjoint : List (Int × Int) → Prop
  | [] => True
  | (base, length) :: rest =>
      (∀ other ∈ rest, Disjoint base length other.1 other.2) ∧ PairwiseDisjoint rest

/-- A caller-owned region past the null cell and below the arena. -/
def RegionBefore (state : Globals) (arenaBase base length : Int) : Prop :=
  1 ≤ base ∧ RegionValid state base length ∧ base + length ≤ arenaBase

/-- The four documented variants (utils.h:70-73). -/
def ValidVariant (variant : Int) : Prop :=
  variant = VARIANT_ORIGINAL ∨ variant = VARIANT_ORIGINAL_NO_PADDING ∨
    variant = VARIANT_URLSAFE ∨ variant = VARIANT_URLSAFE_NO_PADDING

/-- `sodium_base64_ENCODED_LEN(BIN_LEN, VARIANT)` (utils.h:79-88), evaluated as
C evaluates it on LP64 with `BIN_LEN` a `size_t` and `VARIANT` an `int`:

    ((BIN_LEN) / 3U > (SIZE_MAX - 5) / 4U
         ? (size_t)SIZE_MAX
         : (((BIN_LEN) / 3U) * 4U +
            ((((BIN_LEN) - ((BIN_LEN) / 3U) * 3U) |
              (((BIN_LEN) - ((BIN_LEN) / 3U) * 3U) >> 1)) &
             1U) *
                (4U - ((0U - (((VARIANT) & 2U) >> 1)) &
                       (3U - ((BIN_LEN) - ((BIN_LEN) / 3U) * 3U)))) +
            1U))

`(VARIANT) & 2U`, its shift and `0U - ...` are `unsigned int`, zero-extended
where `&` meets the `size_t` operand; everything else is `size_t`. For the
lengths admitted below it is `4 * ⌈n / 3⌉ + 1` with padding and
`⌈4 * n / 3⌉ + 1` without: the text and its terminating NUL. -/
def encodedLenMacro (binLen variant : Int) : Int :=
  let n : BitVec 64 := BitVec.ofInt 64 binLen
  let v : BitVec 32 := BitVec.ofInt 32 variant
  let rem : BitVec 64 := n - (n / 3) * 3
  let neg : BitVec 32 := 0 - ((v &&& 2) >>> 1)
  if (BitVec.allOnes 64 - 5) / 4 < n / 3 then Int.ofNat (BitVec.allOnes 64).toNat
  else
    Int.ofNat ((n / 3) * 4 + ((rem ||| (rem >>> 1)) &&& 1) *
      (4 - (neg.setWidth 64 &&& (3 - rem))) + 1).toNat

/-! ## The driver -/

/-! ## The claim -/

def roundTripPre (state : Globals) : Prop :=
  let bin := state.vars "rt_bin"
  let n := state.vars "rt_bin_len"
  let variant := state.vars "rt_variant"
  let b64 := state.vars "rt_b64"
  let b64Cap := state.vars "rt_b64_cap"
  let b64Out := state.vars "rt_b64_out"
  let hex := state.vars "rt_hex"
  let hexCap := state.vars "rt_hex_cap"
  let hexOut := state.vars "rt_hex_out"
  let lenPtr := state.vars "rt_len_ptr"
  let arenaBase := state.vars "rt_arena_base"
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    ByteString (region state bin n) ∧
    0 ≤ n ∧ n < SIZE_MAX / 2 ∧
    ValidVariant variant ∧
    b64Cap = encodedLenMacro n variant ∧
    hexCap = 2 * n + 1 ∧
    1 ≤ state.vars "mem_cap" - arenaBase ∧
    RegionBefore state arenaBase bin n ∧
    RegionBefore state arenaBase b64 b64Cap ∧
    RegionBefore state arenaBase b64Out n ∧
    RegionBefore state arenaBase hex hexCap ∧
    RegionBefore state arenaBase hexOut n ∧
    RegionBefore state arenaBase lenPtr 1 ∧
    PairwiseDisjoint [(bin, n), (b64, b64Cap), (b64Out, n), (hex, hexCap), (hexOut, n),
      (lenPtr, 1)]

def roundTripPost (state final : Globals) : Prop :=
  let bin := state.vars "rt_bin"
  let n := state.vars "rt_bin_len"
  let variant := state.vars "rt_variant"
  let x := region state bin n
  final.vars "rt_enc_len" = encodedLenMacro n variant ∧
    final.vars "rt_b64_ret" = state.vars "rt_b64" ∧
    final.vars "rt_b64_strlen" = encodedLenMacro n variant - 1 ∧
    final.vars "rt_b64_res" = 0 ∧
    final.vars "rt_b64_out_len" = n ∧
    region final (state.vars "rt_b64_out") n = x ∧
    final.vars "rt_hex_ret" = state.vars "rt_hex" ∧
    final.vars "rt_hex_strlen" = 2 * n ∧
    final.vars "rt_hex_res" = 0 ∧
    final.vars "rt_hex_out_len" = n ∧
    region final (state.vars "rt_hex_out") n = x ∧
    region final bin n = x

/-- The libsodium codecs round trip: for every byte string `x` with
`|x| < SIZE_MAX / 2` (the bound of `sodium_bin2hex`, codecs.c:23) and every
valid variant, with valid disjoint caller buffers, `sodium_base64_encoded_len`
returns the macro's value; `sodium_bin2base64` into a buffer of that size
writes a string of that length minus one, which `sodium_base642bin` decodes
with result 0 back to `x`, `bin_len = |x|`; `sodium_bin2hex` into `2|x| + 1`
bytes writes a string of `2|x|` characters, which `sodium_hex2bin` decodes
with result 0 back to `x`, `bin_len = |x|`; no `sodium_misuse()`, failed
`assert` or out-of-bounds access happens, and `x` is left unchanged.
Relational and fuel-free. -/
def roundTrip : ProgramSpec where
  pre := roundTripPre
  post := roundTripPost

def roundTripCorrect : Prop := roundTrip.holds roundTripProgram

end LHL.Bench.Clib.Sodium.TCB
end
