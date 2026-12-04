-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Mynewt.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The bit-field model

A bit set is a byte string read least significant bit first: bit `k` is bit
`k mod 8` of byte `k / 8`, so the bits are those of the little-endian value
of the bytes. `getBits` is the field of `count` bits from bit `start` on,
as a number; `putBits` writes a number's `count` low bits into a byte string
from bit 0 on, the high bits of a last partial byte kept from the old
contents (`old`, read as bytes: `uint8_t` cells).
-/

namespace LHL.Bench.Clib.Mynewt.IntermediateSpecs

/-- The value of little-endian base-256 digits. -/
def littleEndianValue (bytes : List Int) : Nat :=
  bytes.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Bits `[start, start + count)` of the bit set `bytes`, as a number. -/
def getBits (bytes : List Int) (start count : Nat) : Nat :=
  littleEndianValue bytes / 2 ^ start % 2 ^ count

/-- The `⌈count/8⌉` bytes holding the `count` low bits of `value` from bit 0
on, over the old bytes `old`: a byte all of whose bits are written is
`value`'s, a last partial byte keeps the high bits of the old one. -/
def putBits (old : List Int) (count : Nat) (value : Nat) : List Int :=
  (List.range ((count + 7) / 8)).map fun j =>
    let fresh : Int := (value / 256 ^ j % 256 : Nat)
    if 8 * (j + 1) ≤ count then fresh
    else
      let low : Int := 2 ^ (count - 8 * j)
      (old.getD j 0 % 256) / low * low + fresh % low

/-- The first byte of the bit set at `bitSet` that `bit_set_get_bits`
reads: the one holding bit `startBit`. -/
def sourceBase (bitSet startBit : Int) : Int := bitSet + startBit / 8

/-- The number of bytes it reads, those holding bits `[startBit, startBit +
bitCount)`: `⌈(startBit mod 8 + bitCount) / 8⌉`. -/
def sourceLength (startBit bitCount : Int) : Int := (startBit % 8 + bitCount + 7) / 8

end LHL.Bench.Clib.Mynewt.IntermediateSpecs
