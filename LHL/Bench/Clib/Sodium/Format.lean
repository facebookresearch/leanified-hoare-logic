-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sodium.Code
import LHL.Bench.Clib.Sodium.TCB

/-!
# The two text formats, as pure functions

What the codecs of `codecs.c` compute, written from the formats and not from
the code: hexadecimal (two lowercase digits per byte, most significant nibble
first) and base64 (RFC 4648: the bits of the input, most significant first,
cut into 6-bit groups, the last one completed with zero bits; one character
per group from the standard or the URL-safe alphabet; `=` up to a multiple of
four characters in the padded variants).

Nothing here mentions the program. Characters and bytes are integers, as the
cells of `mem` hold them. The decoders are total functions to `Option`: `none`
on a text the C decoder rejects (with `ignore` null), the bytes otherwise.
`b64Decode` accepts exactly the canonical texts, which is what
`sodium_base642bin` accepts with `ignore` and `b64_end` null: it rejects
non-zero trailing bits, a dangling single character, missing or extra
padding.
-/

namespace LHL.Bench.Clib.Sodium.Format

open LHL.Bench.Clib.Sodium
/-! ## Hexadecimal -/

/-- The lowercase hex digit of a nibble `0..15`: `0`..`9`, `a`..`f`. -/
def hexChar (nibble : Int) : Int :=
  if nibble < 10 then 48 + nibble else 87 + nibble

/-- Two digits per byte, the high nibble first (codecs.c:26-35). -/
def hexEncode : List Int → List Int
  | [] => []
  | byte :: rest => hexChar (byte / 16) :: hexChar (byte % 16) :: hexEncode rest

/-- The value of a hexadecimal digit of either case, `none` for every other
integer (in particular for anything outside `0..255`). -/
def hexValue (c : Int) : Option Int :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c - 87)
  else if 65 ≤ c ∧ c ≤ 70 then some (c - 55)
  else none

/-- Pairs of digits to bytes; `none` on an odd length or a non-digit. -/
def hexDecode : List Int → Option (List Int)
  | [] => some []
  | [_] => none
  | high :: low :: rest =>
      match hexValue high, hexValue low, hexDecode rest with
      | some h, some l, some bytes => some ((16 * h + l) :: bytes)
      | _, _, _ => none

/-! ## Base64 -/

/-- The variants with the URL-safe alphabet (utils.h:72-73). -/
def urlsafe (variant : Int) : Bool :=
  variant == VARIANT_URLSAFE || variant == VARIANT_URLSAFE_NO_PADDING

/-- The variants with `=` padding (utils.h:70, 72). -/
def padded (variant : Int) : Bool :=
  variant == VARIANT_ORIGINAL || variant == VARIANT_URLSAFE

/-- The character of a 6-bit value `0..63`: `A`-`Z`, `a`-`z`, `0`-`9`, then
`+` `/`, or `-` `_` in the URL-safe alphabet. -/
def b64Char (url : Bool) (value : Int) : Int :=
  if value < 26 then value + 65
  else if value < 52 then value + 71
  else if value < 62 then value - 4
  else if value = 62 then (if url then 45 else 43)
  else (if url then 95 else 47)

/-- The 6-bit value of a character of the alphabet, `255` (`0xFF`) for every
other integer. -/
def b64Value (url : Bool) (c : Int) : Int :=
  if 65 ≤ c ∧ c ≤ 90 then c - 65
  else if 97 ≤ c ∧ c ≤ 122 then c - 71
  else if 48 ≤ c ∧ c ≤ 57 then c + 4
  else if c = (if url then 45 else 43) then 62
  else if c = (if url then 95 else 47) then 63
  else 255

/-- Byte `index` of `bytes`, zero past the end. -/
def byteAt (bytes : List Int) (index : Nat) : Int := bytes.getD index 0

/-- The `index`-th 6-bit group of the bits of `bytes` (most significant bit
first, zero bits past the end): bits `6 index .. 6 index + 6`, read out of the
16 bits of the two bytes they straddle. -/
def sextet (bytes : List Int) (index : Nat) : Int :=
  let byte := 6 * index / 8
  let offset := 6 * index % 8
  (byteAt bytes byte * 256 + byteAt bytes (byte + 1)) / 2 ^ (10 - offset) % 64

/-- `⌈4n/3⌉`, the number of 6-bit groups of `n` bytes. -/
def sextetCount (n : Nat) : Nat := (4 * n + 2) / 3

/-- The 6-bit groups of `bytes`, the last one completed with zero bits. -/
def sextets (bytes : List Int) : List Int :=
  (List.range (sextetCount bytes.length)).map (sextet bytes)

/-- The `=` that complete `n` bytes' groups to a multiple of four characters,
in the padded variants. -/
def padLength (variant : Int) (n : Nat) : Nat :=
  if padded variant then (4 - sextetCount n % 4) % 4 else 0

/-- The length of the base64 text of `n` bytes, without its NUL. -/
def b64Length (variant : Int) (n : Nat) : Nat := sextetCount n + padLength variant n

/-- The base64 text of `bytes`, without the terminating NUL. -/
def b64Encode (variant : Int) (bytes : List Int) : List Int :=
  (sextets bytes).map (b64Char (urlsafe variant)) ++
    List.replicate (padLength variant bytes.length) 61

/-- Byte `index` out of the 6-bit groups `groups`: bits `8 index .. 8 index + 8`
of their concatenation, read out of the 12 bits of the two groups they
straddle. -/
def byteOfSextets (groups : List Int) (index : Nat) : Int :=
  let group := 8 * index / 6
  let offset := 8 * index % 6
  (groups.getD group 0 * 64 + groups.getD (group + 1) 0) / 2 ^ (4 - offset) % 256

/-- Canonical decoding: the leading characters of the alphabet are read as
6-bit groups, `⌊3k/4⌋` bytes are taken out of their `k` groups, and the text
is accepted when it is exactly the encoding of those bytes. -/
def b64Decode (variant : Int) (text : List Int) : Option (List Int) :=
  let url := urlsafe variant
  let groups := (text.takeWhile (fun c => b64Value url c != 255)).map (b64Value url)
  let bytes := (List.range (3 * groups.length / 4)).map (byteOfSextets groups)
  if b64Encode variant bytes = text then some bytes else none

end LHL.Bench.Clib.Sodium.Format
