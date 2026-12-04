-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Gauthpam.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The base32 decoding model

The base32 alphabet of RFC 4648, section 6: `A`-`Z` are 0-25 and `2`-`7` are
26-31; google-authenticator-libpam reads it in either case, reads the
commonly mistyped `0`, `1` and `8` as `O`, `L` and `B`, and skips the
separators space, tab, CR, LF and `-` (base32.h). The symbols of a text are
its characters other than separators; the decoded bytes are the complete
bytes of the bit string their values form, five bits per symbol, most
significant first (`m` symbols give `⌊5m/8⌋` bytes; the bits left over are
dropped). Decoding fails at the first character that is neither a separator
nor a symbol, keeping what the symbols before it decoded to.

`base32Decode text bufSize` is what `base32_decode` returns and writes at
`result`: decoding into a buffer of `bufSize` bytes stops once it is full,
and the decoded bytes are NUL-terminated when there is room.
-/

namespace LHL.Bench.Clib.Gauthpam.IntermediateSpecs

open LHL LHL.Bench.Clib LHL.Bench.Clib.Hard
/-- The bytes of the NUL-terminated string at `s` (as `uint8_t` values), up to
and without the NUL. A string meeting `CString state s n` has `n` of them. -/
def cstringAt (state : Globals) (s : Int) : List Int :=
  (((memory state).drop s.toNat).map (BV.norm 8)).takeWhile (· ≠ 0)

/-- Space, tab, CR, LF and `-`, skipped. -/
def isSeparator (c : Int) : Bool := c = 32 ∨ c = 9 ∨ c = 13 ∨ c = 10 ∨ c = 45

/-- The value of a base32 character, either case, `0`, `1`, `8` read as `O`,
`L`, `B`; none for a character outside the alphabet. -/
def symbolValue (c : Int) : Option Int :=
  let c := if c = 48 then 79 else if c = 49 then 76 else if c = 56 then 66 else c
  if 65 ≤ c ∧ c ≤ 90 then some (c - 65)
  else if 97 ≤ c ∧ c ≤ 122 then some (c - 97)
  else if 50 ≤ c ∧ c ≤ 55 then some (c - 50 + 26)
  else none

/-- The values of the symbols before the first invalid character (separators
skipped), and whether there is an invalid character. -/
def symbolValues : List Int → List Int × Bool
  | [] => ([], false)
  | c :: rest =>
      if isSeparator c then symbolValues rest
      else match symbolValue c with
        | some v => let (vs, bad) := symbolValues rest; (v :: vs, bad)
        | none => ([], true)

/-- Bit `i` of the bit string of five-bit values, most significant first. -/
def valueBit (values : List Int) (i : Nat) : Bool :=
  (values.getD (i / 5) 0).toNat.testBit (4 - i % 5)

/-- The complete bytes of the bit string of five-bit values. -/
def valuesToBytes (values : List Int) : List Int :=
  (List.range (5 * values.length / 8)).map fun k =>
    (((List.range 8).map fun j => if valueBit values (8 * k + j) then 2 ^ (7 - j) else 0).sum : Nat)

/-- What `base32_decode` returns for `text` and a buffer of `bufSize` bytes,
and the cells it writes from `result`: the buffer filled when the text
decodes to `bufSize` bytes or more (an invalid character after them is not
reached); otherwise -1 and the bytes decoded before an invalid character; or
the number of bytes and the bytes with their NUL. -/
def base32Decode (text : List Int) (bufSize : Int) : Int × List Int :=
  let (values, bad) := symbolValues text
  let bytes := valuesToBytes values
  if bufSize ≤ 0 then (0, [])
  else if bufSize ≤ bytes.length then (bufSize, bytes.take bufSize.toNat)
  else if bad then (-1, bytes)
  else (bytes.length, bytes ++ [0])

end LHL.Bench.Clib.Gauthpam.IntermediateSpecs
