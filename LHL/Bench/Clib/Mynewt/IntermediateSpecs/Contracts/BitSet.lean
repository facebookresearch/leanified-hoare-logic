-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Mynewt.Code
import LHL.Bench.Clib.Mynewt.IntermediateSpecs.Models.BitSet

/-!
# Contract of the bit-field extraction
-/

namespace LHL.Bench.Clib.Mynewt.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace BitSetGetBits

/-- bit_set.c:48-82. `bit_set_get_bits(bit_set, start_bit, bit_count,
dst_bits)` with `start_bit ≥ 0` (the first bit of the set is bit 0): for
`bit_count > 0`, the `⌈bit_count/8⌉` bytes at `dst_bits` receive the field of
`bit_count` bits from bit `start_bit` on (`getBits`, `putBits`: the high bits
of a last partial byte kept); nothing happens for `bit_count ≤ 0`. Only the
bytes holding the field are read. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [bitSet, startBit, bitCount, dst] =>
        FitsS 32 startBit ∧ 0 ≤ startBit ∧ FitsS 32 bitCount ∧
          (0 < bitCount →
            RegionValid state (sourceBase bitSet startBit) (sourceLength startBit bitCount) ∧
              ByteString (region state (sourceBase bitSet startBit) (sourceLength startBit bitCount)) ∧
              RegionValid state dst ((bitCount + 7) / 8) ∧
              Disjoint (sourceBase bitSet startBit) (sourceLength startBit bitCount)
                dst ((bitCount + 7) / 8))
    | _ => False
  post := fun args state final =>
    match args with
    | [bitSet, startBit, bitCount, dst] =>
        if 0 < bitCount then
          final = withMemory state (writeBlock (memory state) dst
            (putBits (region state dst ((bitCount + 7) / 8)) bitCount.toNat
              (getBits (region state (sourceBase bitSet startBit) (sourceLength startBit bitCount))
                (startBit % 8).toNat bitCount.toNat)))
        else final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end BitSetGetBits

end LHL.Bench.Clib.Mynewt.IntermediateSpecs
