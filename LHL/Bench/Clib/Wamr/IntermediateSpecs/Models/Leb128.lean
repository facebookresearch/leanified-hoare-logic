-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Wamr.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The LEB128 reading model

WebAssembly 1.0, section 5.2.2 ("Integers"): an `N`-bit integer is the
LEB128 sequence of 7-bit groups, least significant first, every byte but the
last carrying the continuation bit `0x80`, in at most `⌈N/7⌉` bytes; in a
number of `⌈N/7⌉` bytes the bits of the last group beyond the `N` the value
has must be zero (unsigned) or copies of the sign bit (signed). A signed
number of fewer bytes is the sign extension of its groups.

`lebRead` is what `bh_leb_read` makes of it, the code's own choices kept:

* the byte count limit is tested before the end of the input, so a number
  running past both is `TOO_LONG`;
* the final-group test is made for `u32`, `s32` and `s64` only: an `u64` of
  ten bytes keeps the low 64 bits of its payload whatever its last group,
  and a `maxbits` other than 32 and 64 is neither tested nor sign-extended;
* the result is a `uint64`: a short `s32` or `s64` is sign-extended to 64
  bits, but a five-byte `s32` is its 35-bit payload, not sign-extended.
-/

namespace LHL.Bench.Clib.Wamr.IntermediateSpecs

/-- `bh_leb_read_status_t` (`bh_leb128.h`). -/
def lebSuccess : Int := 0
def lebTooLong : Int := 1
def lebOverflow : Int := 2
def lebUnexpectedEnd : Int := 3

/-- `⌈N/7⌉`: the most bytes an `N`-bit LEB128 number may take. -/
def lebMaxBytes (maxbits : Nat) : Nat := (maxbits + 6) / 7

/-- The length of the LEB128 number at the head of `bytes`, of at most
`limit` bytes: the first byte below `0x80` ends it. `TOO_LONG` when `limit`
bytes all carry the continuation bit, `UNEXPECTED_END` when the input ends
first; the count is tested first. -/
def lebLength : List Int → Nat → Except Int Nat
  | _, 0 => .error lebTooLong
  | [], _ + 1 => .error lebUnexpectedEnd
  | b :: rest, limit + 1 => if b < 128 then .ok 1 else (lebLength rest limit).map (· + 1)

/-- The payload of the groups: `Σ (b_j mod 128) · 128^j`. -/
def lebPayload : List Int → Int
  | [] => 0
  | b :: rest => b % 128 + 128 * lebPayload rest

/-- The last group `g` of a number of `⌈N/7⌉` bytes fits the `r` bits of the
value it still carries: unsigned, `g < 2^r`; signed, `g` read as a signed
7-bit group lies in `[-2^(r-1), 2^(r-1))`. -/
def lastGroupFits (signed : Bool) (r : Nat) (g : Int) : Bool :=
  if signed then
    let s := if 64 ≤ g then g - 128 else g
    decide (-(2 : Int) ^ (r - 1) ≤ s ∧ s < 2 ^ (r - 1))
  else decide (g < 2 ^ r)

/-- `bh_leb_read` on the input bytes `bytes`, for an `maxbits`-bit number,
signed or not: the result as a `uint64` and the number's length in bytes, or
the error status. -/
def lebRead (bytes : List Int) (maxbits : Nat) (signed : Bool) : Except Int (Int × Nat) :=
  match lebLength bytes (lebMaxBytes maxbits) with
  | .error status => .error status
  | .ok n =>
      let value := lebPayload (bytes.take n)
      let last := bytes.getD (n - 1) 0
      if maxbits ≤ 7 * n then
        -- all `⌈N/7⌉` bytes: the final group is tested (u32, s32, s64)
        if (maxbits == 32 || (signed && maxbits == 64)) &&
            !lastGroupFits signed (maxbits - 7 * (n - 1)) last then .error lebOverflow
        else .ok (value % 2 ^ 64, n)
      else if signed && (maxbits == 32 || maxbits == 64) && 64 ≤ last then
        -- the sign extension of a short signed number, as a `uint64`
        .ok ((value - 2 ^ (7 * n)) % 2 ^ 64, n)
      else .ok (value, n)

end LHL.Bench.Clib.Wamr.IntermediateSpecs
