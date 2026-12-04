-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Dwarf.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The LEB128 model

`slebEncode v` is the signed LEB128 encoding of the integer `v` (DWARF 5,
section 7.6): seven-bit groups of `v`'s two's complement, least significant
first, every byte but the last with its continuation bit `0x80`; the encoding
stops at the first group after which the rest of `v` is its sign
(`v / 128` is 0 and the group's bit 6 is clear, or `v / 128` is -1 and bit 6
is set). `/` and `%` are Lean's Euclidean operators: `v / 128` is the
arithmetic shift right by 7, `v % 128` the low seven bits.
-/

namespace LHL.Bench.Clib.Dwarf.IntermediateSpecs

/-- The encoding stops after the group `v % 128`: the rest, `v / 128`, is
the sign that the group's bit 6 carries. -/
def slebLast (v : Int) : Prop :=
  (v / 128 = 0 ∧ v % 128 < 64) ∨ (v / 128 = -1 ∧ 64 ≤ v % 128)

instance (v : Int) : Decidable (slebLast v) := by unfold slebLast; infer_instance

/-- The signed LEB128 encoding of `v`, one byte value per element. -/
def slebEncode (v : Int) : List Int :=
  if slebLast v then [v % 128] else (v % 128 + 128) :: slebEncode (v / 128)
termination_by v.natAbs
decreasing_by
  simp only [slebLast, not_or, not_and, Int.not_lt] at *
  omega

end LHL.Bench.Clib.Dwarf.IntermediateSpecs
