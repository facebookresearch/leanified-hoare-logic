-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Rhash.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The base32 model

`base32Encode bytes upper` is the base32 encoding of a byte string (RFC 4648,
section 6), without the `=` padding: the bytes form a bit string, most
significant bit of each byte first; symbol `k` encodes bits `5k .. 5k+4` of
it, the bits past its end read as zero, and there are `⌈8n/5⌉` symbols for `n`
bytes (`base32Length`, librhash's `BASE32_LENGTH`). A symbol value `v < 26`
is the letter `v` (upper or lower case), the others the digits `'2' .. '7'`.
-/

namespace LHL.Bench.Clib.Rhash.IntermediateSpecs

/-- Bit `i` of the byte string, most significant bit of each byte first;
`false` past its end. -/
def bitAt (bytes : List Int) (i : Nat) : Bool :=
  i < 8 * bytes.length && ((bytes.getD (i / 8) 0).toNat.testBit (7 - i % 8))

/-- The five bits from bit `5k`, the first the most significant. -/
def group5 (bytes : List Int) (k : Nat) : Nat :=
  ((List.range 5).map fun j => if bitAt bytes (5 * k + j) then 2 ^ (4 - j) else 0).sum

/-- The number of symbols of `n` bytes: `⌈8n/5⌉`. -/
def base32Length (n : Nat) : Nat := (8 * n + 4) / 5

/-- The RFC 4648 base32 alphabet, upper or lower case. -/
def base32Symbol (upper : Bool) (v : Nat) : Int :=
  if v < 26 then (if upper then 65 else 97) + v else 50 + (v - 26 : Nat)

/-- The base32 text of the byte string, one character code per element. -/
def base32Encode (bytes : List Int) (upper : Bool) : List Int :=
  (List.range (base32Length bytes.length)).map fun k => base32Symbol upper (group5 bytes k)

end LHL.Bench.Clib.Rhash.IntermediateSpecs
