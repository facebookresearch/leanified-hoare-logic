-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Bitarray.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The bit array model

A bit array of `n` bits is stored in 64-bit words, bit `k` being bit
`k mod 64` of word `k / 64` (bit 0 the least significant). The next set bit
at or after `offset` is the least `k` with `offset ≤ k < n` whose bit is
set, if any. The number of trailing zeros of a 64-bit word is the index of
its least significant set bit, 64 for 0.
-/

namespace LHL.Bench.Clib.Bitarray.IntermediateSpecs

/-- The index of the least significant set bit of a 64-bit word, 64 for 0. -/
def ctz64 (x : Int) : Int :=
  (((List.range 64).find? (fun k => x.toNat.testBit k)).getD 64 : Nat)

/-- Bit `k` of the bit array stored in `words`. -/
def bitAt (words : List Int) (k : Nat) : Bool :=
  (words.getD (k / 64) 0).toNat.testBit (k % 64)

/-- The least set bit `k` with `offset ≤ k < n`. -/
def nextSetBit (words : List Int) (offset n : Nat) : Option Nat :=
  (List.range' offset (n - offset)).find? (bitAt words)

end LHL.Bench.Clib.Bitarray.IntermediateSpecs
